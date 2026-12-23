import Target

open Matrix

-- Column orthogonality, adapted from our proof of 7AE5, and the four equal cells.
theorem LW.inv {n : ℕ} (i : Fin n) (x : LiWangW_Label n) :
    LiWangW_flipBit i (LiWangW_flipBit i x) = x := by
  funext a
  by_cases h : a = i <;> simp [LiWangW_flipBit, h]

theorem LW.comm {n : ℕ} (i j : Fin n) (x : LiWangW_Label n) :
    LiWangW_flipBit i (LiWangW_flipBit j x) = LiWangW_flipBit j (LiWangW_flipBit i x) := by
  funext a
  by_cases h : a = i <;> by_cases g : a = j <;> simp [LiWangW_flipBit, h, g] <;> grind

noncomputable def LW.s {n : ℕ} (i : Fin n) (x : LiWangW_Label n) : ℂ :=
  (-1 : ℂ) ^ LiWangW_prefixWeight i x

theorem LW.same {n : ℕ} (i j : Fin n) (x : LiWangW_Label n) (h : j ≤ i) :
    LW.s j (LiWangW_flipBit i x) = LW.s j x := by
  unfold LW.s LiWangW_prefixWeight
  congr 2
  ext a
  by_cases e : a = i
  · subst a
    simp [not_lt.mpr h]
  · simp [LiWangW_flipBit, e]

theorem LW.change {n : ℕ} (i j : Fin n) (x : LiWangW_Label n) (h : i < j) :
    LW.s j (LiWangW_flipBit i x) = -LW.s j x := by
  have aux (z : LiWangW_Label n) (hz : z i = false) :
      LW.s j (LiWangW_flipBit i z) = -LW.s j z := by
    let A := Finset.univ.filter fun a : Fin n => a < j ∧ z a = true
    have e : (Finset.univ.filter fun a : Fin n => a < j ∧ LiWangW_flipBit i z a = true) =
        insert i A := by
      ext a
      by_cases d : a = i
      · subst a
        simp [LiWangW_flipBit, hz, h]
      · simp [LiWangW_flipBit, A, d]
    have ni : i ∉ A := by simp [A,hz]
    unfold LW.s LiWangW_prefixWeight
    rw [e, Finset.card_insert_of_notMem ni, pow_succ, mul_neg_one]
  cases he : x i with
  | false => exact aux x he
  | true =>
    have e := aux (LiWangW_flipBit i x) (by simp [LiWangW_flipBit,he])
    rw [LW.inv] at e
    exact neg_eq_iff_eq_neg.mp e.symm

noncomputable def LW.term {n : ℕ} (x y : LiWangW_Label n) (i j : Fin n) : ℂ :=
  if y = LiWangW_flipBit j (LiWangW_flipBit i x) then
    LW.s i x * LW.s j (LiWangW_flipBit i x) else 0

theorem LW.swap {n : ℕ} (x y : LiWangW_Label n) (i j : Fin n) (h : i < j) :
    LW.term x y i j = - LW.term x y j i := by
  unfold LW.term
  rw [LW.comm j i, LW.change i j x h, LW.same j i x h.le]
  split <;> ring

theorem LW.prefix_self {n : ℕ} (i : Fin n) (x : LiWangW_Label n) :
    LiWangW_prefixWeight i (LiWangW_flipBit i x) = LiWangW_prefixWeight i x := by
  unfold LiWangW_prefixWeight
  congr 1
  ext a
  by_cases h : a = i <;> simp [LiWangW_flipBit, h]

theorem LW.column_term {n : ℕ} (a x : LiWangW_Label n) (i : Fin n) :
    (if x = LiWangW_flipBit i a then (-1 : ℂ) ^ LiWangW_prefixWeight i a else 0) =
    (if a = LiWangW_flipBit i x then LW.s i x else 0) := by
  by_cases h : x = LiWangW_flipBit i a
  · have ha : a = LiWangW_flipBit i x := by rw [h, LW.inv]
    rw [ite_eq_left h, ite_eq_left ha, LW.s, ha, LW.prefix_self]
  · have ha : ¬ a = LiWangW_flipBit i x := by
      intro ha
      apply h
      rw [ha, LW.inv]
    rw [ite_eq_right h, ite_eq_right ha]

theorem LW.column_eq {n : ℕ} (a x : LiWangW_Label n) :
    LiWangW_wColumn a x =
      ∑ i : Fin n, if a = LiWangW_flipBit i x then LW.s i x else 0 := by
  unfold LiWangW_wColumn
  apply Finset.sum_congr rfl
  intro i hi
  exact LW.column_term a x i

theorem LW.expand {n : ℕ} (x y : LiWangW_Label n) :
    (∑ a : LiWangW_Label n, LiWangW_wColumn a x * star (LiWangW_wColumn a y)) =
    ∑ i : Fin n, ∑ j : Fin n, LW.term x y i j := by
  simp_rw [LW.column_eq _ x, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold LiWangW_wColumn
  rw [star_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold LW.term LW.s
  split <;> simp_all

theorem LW.diag {n : ℕ} (x y : LiWangW_Label n) (i : Fin n) :
    LW.term x y i i = if x = y then 1 else 0 := by
  unfold LW.term
  rw [LW.inv, LW.same i i x le_rfl]
  unfold LW.s
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [eq_comm (a := y)]

theorem LW.orth {n : ℕ} (x y : LiWangW_Label n) :
    (∑ a : LiWangW_Label n, LiWangW_wColumn a x * star (LiWangW_wColumn a y)) =
    if x = y then (n : ℂ) else 0 := by
  rw [LW.expand]
  let t := LW.term x y
  have double : (∑ i, ∑ j, t i j) + (∑ i, ∑ j, t i j) =
      ∑ i, ∑ j, (t i j + t j i) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
  have each (i : Fin n) : (∑ j, (t i j + t j i)) = 2 * (if x = y then (1:ℂ) else 0) := by
    rw [Finset.sum_eq_single i]
    · rw [two_mul, show t i i = _ from LW.diag x y i]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [show t j i = -t i j from LW.swap x y j i h, add_neg_cancel]
      · rw [show t i j = -t j i from LW.swap x y i j h, neg_add_cancel]
    · simp
  simp_rw [each] at double
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [two_mul, double]
  by_cases h : x = y <;> simp [h]
  ring

def LW.par {n : ℕ} (x : LiWangW_Label n) : Bool :=
  decide (Odd (Finset.univ.filter fun i => x i = true).card)

theorem LW.par_flip {n : ℕ} (x : LiWangW_Label n) (i : Fin n) :
    LW.par (LiWangW_flipBit i x) = !(LW.par x) := by
  have aux (z : LiWangW_Label n) (hz : z i = false) :
      LW.par (LiWangW_flipBit i z) = !(LW.par z) := by
    let A := Finset.univ.filter fun a => z a = true
    have e : (Finset.univ.filter fun a => LiWangW_flipBit i z a = true) =
        insert i A := by
      ext a
      by_cases d : a = i
      · subst a
        simp [LiWangW_flipBit, hz]
      · simp [LiWangW_flipBit, A, d]
    have ni : i ∉ A := by simp [A,hz]
    unfold LW.par
    rw [e, Finset.card_insert_of_notMem ni]
    apply Bool.eq_iff_iff.mpr
    simp [Nat.odd_iff, A]
    omega
  cases h : x i
  · exact aux x h
  · have g := aux (LiWangW_flipBit i x) (by simp [LiWangW_flipBit,h])
    rw [LW.inv] at g
    rw [g, Bool.not_not]

def LW.cell {n : ℕ} (a : Fin n) (b c : Bool) : Finset (LiWangW_Label n) :=
  Finset.univ.filter fun x => x a = b ∧ LW.par x = c

theorem LW.cell_flip {n : ℕ} (a i : Fin n) (b c : Bool) :
    (LW.cell a b c).card = (LW.cell a (if a = i then !b else b) (!c)).card := by
  apply Finset.card_bij' (fun x _ => LiWangW_flipBit i x) (fun x _ => LiWangW_flipBit i x)
  · intro x hx
    simp [LW.cell] at hx
    simp only [LW.cell, Finset.mem_filter, Finset.mem_univ, true_and, LW.par_flip]
    simp [LiWangW_flipBit,hx]
  · intro x hx
    simp [LW.cell] at hx
    simp only [LW.cell, Finset.mem_filter, Finset.mem_univ, true_and, LW.par_flip]
    simp [LiWangW_flipBit,hx]
    split <;> simp_all
  · exact fun x _ => LW.inv i x
  · exact fun x _ => LW.inv i x

theorem LW.size {n : ℕ} (hn : 3 ≤ n) (a i : Fin n) (h : a ≠ i) :
    (Finset.univ \ LW.cell a false false).card = 2^n - 2^(n-2) := by
  have e (b c : Bool) : (LW.cell a b c).card = (LW.cell a b (!c)).card := by
    simpa [h] using LW.cell_flip a i b c
  have f := LW.cell_flip a a false false
  simp at f
  have split (b : Bool) :
      (LW.cell a b true).card + (LW.cell a b false).card =
      (Finset.univ.filter fun x : LiWangW_Label n => x a = b).card := by
    simpa [LW.cell, Finset.filter_filter] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun x : LiWangW_Label n => x a = b)
        (fun x => LW.par x = true))
  have total : (Finset.univ.filter fun x : LiWangW_Label n => x a = true).card +
      (Finset.univ.filter fun x : LiWangW_Label n => x a = false).card = 2^n := by
    simpa [LiWangW_Label, Fintype.card_fun] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (LiWangW_Label n)))
        (fun x => x a = true))
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have card : (Finset.univ : Finset (LiWangW_Label n)).card = 2^n := by
    simp [LiWangW_Label]
  have pow : 2^n = 2^(n-2)*4 := by
    conv => lhs; rw [show n = n - 2 + 2 by omega, pow_add]
    rfl
  have h₁ := e true false
  have h₂ := e false false
  simp only [Bool.not_false] at h₁ h₂
  have := split true
  have ht := split false
  omega

-- The real symmetric signed sum squares to n times the identity.
namespace LW
variable {n : ℕ}
abbrev L := LiWangW_Label
abbrev Mat (n : ℕ) := Matrix (L n) (L n) ℂ
noncomputable def U (n : ℕ) : Mat n := Matrix.of LiWangW_wColumn
theorem symm (x y : L n) : U n x y = U n y x := by
  change LiWangW_wColumn x y = LiWangW_wColumn y x
  rw [LW.column_eq]
  rfl
theorem realU (x y : L n) : star (U n x y) = U n x y := by
  simp [U, LiWangW_wColumn, star_sum, apply_ite star]
theorem square : U n * U n = (n : ℂ) • (1 : Mat n) := by
  ext x y
  rw [Matrix.mul_apply]
  have h := LW.orth x y
  change (∑ a, U n a x * star (U n a y)) = _ at h
  simp_rw [realU] at h
  simp_rw [symm x]
  simpa [Matrix.one_apply, smul_eq_mul] using h
end LW

-- Conjugation by the unnormalized signed sum and the two cut operators.
namespace LW
variable {n : ℕ}
abbrev f := @LiWangW_flipBit
noncomputable def X (k : Fin n) : Mat n :=
  Matrix.of fun x y => if y = f k x then 1 else 0
noncomputable def T (k : Fin n) : Mat n :=
  Matrix.of fun x y => if y = f k x then LW.s k x else 0
noncomputable def z (k : Fin n) (x : L n) : ℂ := if x k then -1 else 1
noncomputable def D (k : Fin n) : Mat n := Matrix.diagonal (z k)
theorem X_left (k : Fin n) (M : Mat n) (x y : L n) :
    (X k * M) x y = M (f k x) y := by
  simp [Matrix.mul_apply, X, ite_mul]
theorem X_right (k : Fin n) (M : Mat n) (x y : L n) :
    (M * X k) x y = M x (f k y) := by
  have h (a : L n) : y = f k a ↔ a = f k y := by
    constructor <;> intro e <;> rw [e] <;> simp [f, LW.inv]
  simp [Matrix.mul_apply, X, h, mul_ite]
theorem T_left (k : Fin n) (M : Mat n) (x y : L n) :
    (T k * M) x y = s k x * M (f k x) y := by
  simp [Matrix.mul_apply, T, ite_mul]
theorem Tsq (k : Fin n) : T k * T k = 1 := by
  ext x y
  rw [T_left]
  simp [T, f, LW.inv, same k k x le_rfl, Matrix.one_apply, mul_ite, eq_comm (a := y)]
  unfold s
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
theorem Usum : U n = ∑ i : Fin n, T i := by
  ext x y
  simp [Matrix.sum_apply, U, T, f, LiWangW_wColumn, s]
theorem DT (k i : Fin n) :
    T i * D k = if i = k then -(D k * T i) else D k * T i := by
  ext x y
  by_cases e : y = f i x
  · subst y
    by_cases h : i = k
    · subst i
      cases hx : x k <;> simp [D, T, f, z, LiWangW_flipBit, hx]
    · simp [D, T, f, z, LiWangW_flipBit, h, Ne.symm h, mul_comm]
  · split <;> simp [D, T, e]
theorem DU (k : Fin n) : U n * D k = D k * U n - (2 : ℂ) • (D k * T k) := by
  rw [Usum, Finset.sum_mul, Finset.mul_sum]
  have h : ∀ i : Fin n, T i * D k =
      D k * T i - if i = k then (2 : ℂ) • (D k * T k) else 0 := by
    intro i
    rw [DT]
    by_cases e : i = k
    · subst i
      simp only [ite_true]
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      abel
    · simp [e]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp

noncomputable def conjU (M : Mat n) := U n * M * U n
theorem product (M N : Mat n) :
    conjU M * conjU N = (n : ℂ) • conjU (M * N) := by
  unfold conjU
  rw [← mul_assoc, ← mul_assoc, mul_assoc (U n * M), square]
  simp [mul_assoc]
theorem commutes (M N : Mat n) (h : M * N = N * M) :
    conjU M * conjU N = conjU N * conjU M := by
  rw [product, h, product]
theorem csq (M : Mat n) (h : M * M = 1) :
    conjU M * conjU M = (n : ℂ) • (n : ℂ) • (1 : Mat n) := by
  rw [product,h,conjU,mul_one,square]
theorem Xsq (k : Fin n) : X k * X k = 1 := by
  ext x y
  rw [X_left]
  simp [X,f,inv,Matrix.one_apply,eq_comm (a := y)]
theorem Dsq (k : Fin n) : D k * D k = 1 := by
  ext x y
  cases h : x k <;> by_cases e : x = y <;> simp [D, z, Matrix.one_apply, e] <;> grind
end LW

-- The conjugated Z connects double flips. The conjugated X switches parity.
namespace LW
variable {n : ℕ}
theorem Unz {x y : L n} (h : U n x y ≠ 0) : ∃ i, y = f i x := by
  by_contra! bad
  apply h
  simp [U, LiWangW_wColumn, bad]
theorem flip_inj (x : L n) : Function.Injective (fun i => f i x) := by
  intro i j h
  by_contra e
  have g := congrFun h i
  cases hx : x i <;> simp [f,LiWangW_flipBit,e,hx] at g
theorem Uflip (x : L n) (i : Fin n) : U n x (f i x) = s i x := by
  change (∑ j : Fin n, if f i x = f j x then s j x else 0) = _
  simp [(flip_inj x).eq_iff]
theorem Aeq (k : Fin n) (x y : L n) :
    conjU (D k) x y =
      z k x * ((if x = y then (n : ℂ) else 0) - 2 * (s k x * U n (f k x) y)) := by
  rw [conjU, DU, sub_mul, smul_mul_assoc, mul_assoc, square, mul_assoc]
  simp [D, Matrix.diagonal_apply, mul_comm, T_left, mul_sub, mul_left_comm]
  ring
theorem Asupp (k : Fin n) {x y : L n} (h : conjU (D k) x y ≠ 0) :
    ∃ i, y = f i (f k x) := by
  by_contra! e
  have hn : x ≠ y := by simpa [f,LW.inv,eq_comm] using e k
  have hu : U n (f k x) y = 0 := by
    by_contra hu
    exact (Unz hu).elim fun i hi => e i hi
  simp [Aeq,hn,hu] at h
theorem Aedge (k i : Fin n) (x : L n) (hi : i ≠ k) :
    conjU (D k) x (f i (f k x)) ≠ 0 := by
  have e : x ≠ f i (f k x) := by
    intro h
    apply hi
    apply flip_inj (f k x)
    simpa [f,inv] using h.symm
  rw [Aeq, Uflip, ite_eq_right e]
  cases hx : x k <;> simp [z,s,hx]
theorem Apar (k : Fin n) {x y : L n} (h : conjU (D k) x y ≠ 0) :
    par y = par x := by
  obtain ⟨i,rfl⟩ := Asupp k h
  simp [f,par_flip]
theorem Bpar (k : Fin n) {x y : L n} (h : conjU (X k) x y ≠ 0) :
    par y = !(par x) := by
  by_contra e
  apply h
  rw [conjU,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  rw [X_right]
  by_cases b : U n x (f k a) = 0
  · rw [b,zero_mul]
  by_cases c : U n a y = 0
  · rw [c,mul_zero]
  obtain ⟨i,hi⟩ := Unz b
  obtain ⟨j,hj⟩ := Unz c
  have he := congrArg par hi
  simp [f,par_flip] at he
  simp [hj,f,par_flip,he] at e
end LW

-- Double flips through a fixed coordinate connect all odd labels.
namespace LW
variable {n : ℕ}
theorem connected (k : Fin n) (g : LiWangW_Label n → ℂ)
    (step : ∀ x, par x = true → ∀ i, i ≠ k →
      g x = g (LiWangW_flipBit i (LiWangW_flipBit k x)))
    (x y : LiWangW_Label n) (hx : par x = true) (hy : par y = true) : g x = g y := by
  let dif (z : LiWangW_Label n) := Finset.univ.filter fun j => j ≠ k ∧ z j ≠ y j
  suffices h : ∀ (m : ℕ) (z : LiWangW_Label n), par z = true → (dif z).card ≤ m → g z = g y from
    h _ x hx le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro z hz hm
    by_cases h : ∀ i, i ≠ k → z i = y i
    · by_cases e : z k = y k
      · have eq : z = y := by
          funext j
          by_cases hj : j = k
          · rwa [hj]
          exact h j hj
        rw [eq]
      · have eq : LiWangW_flipBit k z = y := by
          funext j
          by_cases hj : j = k
          · subst j
            cases a : z k <;> cases b : y k <;> simp_all [LiWangW_flipBit]
          simp [LiWangW_flipBit,hj,h j hj]
        rw [← eq,par_flip,hz] at hy
        contradiction
    push Not at h
    obtain ⟨i,hi,hne⟩ := h
    let w := LiWangW_flipBit i (LiWangW_flipBit k z)
    have hd : dif w ⊂ dif z := by
      refine (Finset.ssubset_iff_of_subset ?_).mpr ?_
      swap
      · exact ⟨i,by simp [dif,hi,hne], by
          cases a : z i <;> cases b : y i <;>
            simp [dif,w,LiWangW_flipBit] <;> grind⟩
      · intro j hj
        simp [dif] at hj ⊢
        have e : j ≠ i := by
          rintro rfl
          cases a : z j <;> cases b : y j <;>
            simp [w,LiWangW_flipBit,hi,a,b] at hj <;> grind
        simpa [w, LiWangW_flipBit, e, hj.1] using hj.2
    rw [step z hz i hi]
    exact ih (dif w).card (lt_of_lt_of_le (Finset.card_lt_card hd) hm) w
      (by simp [w,par_flip,hz]) le_rfl
end LW

-- Commutation propagates a common diagonal value on the odd block.
namespace LW
variable {n : ℕ}
def keep (a : Fin n) (x : L n) := par x = true ∨ x a = true
def good (a : Fin n) (M : Mat n) : Prop :=
  ∀ x y, keep a x → keep a y → x ≠ y → M x y = 0
theorem diagOdd (k a : Fin n) (M : Mat n)
    (ha : M * conjU (D k) = conjU (D k) * M) (h : good a M)
    (x y : L n) (hx : par x = true) (hy : par y = true) : M x x = M y y := by
  refine connected k (fun z => M z z) ?_ x y hx hy
  intro z hz i hi
  let w := f i (f k z)
  have hw : par w = true := by simp [w,f,par_flip,hz]
  have eq := congrArg (fun N : Mat n => N z w) ha
  change (M * conjU (D k)) z w = (conjU (D k) * M) z w at eq
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single z, Finset.sum_eq_single w] at eq
  · apply mul_right_cancel₀ (Aedge k i z hi)
    exact eq.trans (mul_comm _ _)
  · intro u _ hu
    by_cases b : conjU (D k) z u = 0
    · rw [b,zero_mul]
    rw [h u w (.inl ((Apar k b).trans hz)) (.inl hw) hu,mul_zero]
  · simp
  · intro u _ hu
    by_cases b : conjU (D k) u w = 0
    · rw [b,mul_zero]
    rw [h z u (.inl hz) (.inl ((Apar k b).symm.trans hw)) (Ne.symm hu),zero_mul]
  · simp
end LW

-- The invertible parity switch transports vanishing to the even block.
namespace LW
variable {n : ℕ}
theorem evenZero (hn : 3 ≤ n) (k : Fin n) (M : Mat n)
    (hb : M * conjU (X k) = conjU (X k) * M)
    (h : ∀ x y, par x = true → par y = true → M x y = 0)
    (x y : L n) (hx : par x = false) (hy : par y = false) : M x y = 0 := by
  let B := conjU (X k)
  have bs : B * B = (n : ℂ) • (n : ℂ) • (1 : Mat n) := csq _ (Xsq k)
  have h1 : (B * M * B) x y = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases b : B j y = 0
    · rw [b,mul_zero]
    have hj : par j = true := by
      have e := Bpar k b
      simp [hy] at e
      exact e
    suffices e : (B * M) x j = 0 by rw [e,zero_mul]
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases c : B x i = 0
    · rw [c,zero_mul]
    rw [h i j (by rw [Bpar k c,hx]; rfl) hj,mul_zero]
  change M * B = B * M at hb
  rw [← hb, mul_assoc, bs] at h1
  have nz : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simpa [smul_eq_mul,nz] using h1
end LW

-- Translate the registered overlap into a matrix entry.
namespace LW
variable {n : ℕ}
abbrev BL (k : Fin n) := LiWangW_BlockLabel n k
def drop (k : Fin n) (x : L n) : BL k := fun j => x j
def splitLabel (k : Fin n) : L n ≃ Bool × BL k where
  toFun x := (x k, drop k x)
  invFun u := LiWangW_insertBit k u.1 u.2
  left_inv x := by
    funext i
    by_cases h : i = k <;> simp [LiWangW_insertBit, drop, h]
  right_inv u := by
    apply Prod.ext
    · simp [LiWangW_insertBit]
    · funext j
      simp [LiWangW_insertBit,drop,j.property]
noncomputable def lift (k : Fin n) (E : Matrix (BL k) (BL k) ℂ) : Mat n :=
  Matrix.of fun x y => if x k = y k then E (drop k x) (drop k y) else 0
theorem liftD (k : Fin n) (E : Matrix (BL k) (BL k) ℂ) :
    lift k E * D k = D k * lift k E := by
  ext x y
  by_cases e : x k = y k <;> simp [lift,D,z,e,mul_comm]
theorem dropf (k : Fin n) (x : L n) : drop k (f k x) = drop k x := by
  funext i
  simp [drop,f,LiWangW_flipBit,i.property]
theorem liftX (k : Fin n) (E : Matrix (BL k) (BL k) ℂ) :
    lift k E * X k = X k * lift k E := by
  ext x y
  rw [X_right, X_left]
  simp only [lift, of_apply, dropf]
  cases hx : x k <;> cases hy : y k <;> simp [f,LiWangW_flipBit,hx,hy]
theorem sum_split (k : Fin n) (g : L n → ℂ) :
    ∑ x, g x = ∑ b : Bool, ∑ u : BL k, g (LiWangW_insertBit k b u) := by
  rw [← Equiv.sum_comp (splitLabel k).symm g, Fintype.sum_prod_type]
  rfl
theorem overlap (k : Fin n) (E : Matrix (BL k) (BL k) ℂ) (x y : L n) :
    conjU (lift k E) x y = LiWangW_overlap k E x y := by
  rw [conjU,Matrix.mul_assoc,Matrix.mul_apply, sum_split k]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro u _
  rw [Matrix.mul_apply,sum_split k]
  have ins (a : Bool) (v : BL k) : drop k (LiWangW_insertBit k a v) = v := by
    funext j
    simp [drop,LiWangW_insertBit,j.property]
  have atK (a : Bool) (v : BL k) : LiWangW_insertBit k a v k = a := by
    simp [LiWangW_insertBit]
  simp only [lift, of_apply, atK, ins, ite_mul, zero_mul, ← Finset.ite_sum_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [symm _ y, ← mul_assoc]
  change _ = star (U n x _) * _ * U n y _
  rw [realU]
end LW

-- Each missing label is isolated by a double flip, except at the distinguished cut.
-- At that cut, squaring the conjugated Z separates its two eigenvalues from n-2.
namespace LW
variable {n : ℕ}
theorem Atrans (k : Fin n) : (conjU (D k))ᵀ = conjU (D k) := by
  have h : (U n)ᵀ = U n := by ext x y; exact symm y x
  simp [conjU, D, Matrix.transpose_mul, h, mul_assoc]
theorem Adiag (k : Fin n) (x : L n) (hx : x k = false) :
    conjU (D k) x x = (n : ℂ) - 2 := by
  have he : U n (f k x) x = s k x := by rw [symm, Uflip]
  rw [Aeq,he]
  have hs : s k x * s k x = 1 := by
    unfold s
    rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  simp [hs,z,hx]
theorem rowZero (k a : Fin n) (M : Mat n)
    (ha : M * conjU (D k) = conjU (D k) * M) (h : good a M)
    (x y : L n) (hx : keep a x) (hy : par y = true) (hh : par x = false) :
    (conjU (D k) * M) x y = 0 := by
  rw [← ha, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases e : conjU (D k) j y = 0
  · rw [e,mul_zero]
  have hj := (Apar k e).symm.trans hy
  rw [h x j hx (.inl hj) (by grind),zero_mul]

theorem rowMiss (k : Fin n) (M : Mat n)
    (x y : L n) (hx : x k = false) (_hy : par y = true) (hh : par x = false)
    (h : ∀ j : L n, j k = true → par j = false → M j y = 0) :
    (conjU (D k) * M) x y = ((n : ℂ) - 2) * M x y := by
  rw [Matrix.mul_apply,Finset.sum_eq_single x]
  · rw [Adiag k x hx]
  · intro j _ hj
    by_cases e : conjU (D k) x j = 0
    · rw [e,zero_mul]
    have hp := (Apar k e).trans hh
    obtain ⟨i,rfl⟩ := Asupp k e
    have hi : i ≠ k := by rintro rfl; simp [f,inv] at hj
    rw [h _ (by simp [f,LiWangW_flipBit,Ne.symm hi,hx]) hp,mul_zero]
  · simp

theorem first (hn : 3 ≤ n) (k : Fin n) (M : Mat n)
    (ha : M * conjU (D k) = conjU (D k) * M) (h : good k M)
    (x y : L n) (hx : x k = false) (hy : par y = true) (hh : par x = false) :
    M x y = 0 := by
  let A := conjU (D k)
  have r := rowMiss k M x y hx hy hh (fun j hj hp => h j y (.inr hj) (.inl hy) (by grind))
  have s := rowMiss k (A * M) x y hx hy hh
    (fun j hj hp => rowZero k k M ha h j y (.inr hj) hy hp)
  change (A * (A * M)) x y = _ at s
  have aa : A * A = (n : ℂ) • (n : ℂ) • (1 : Mat n) := csq _ (Dsq k)
  change (A * M) x y = _ at r
  rw [← mul_assoc, aa, r] at s
  simp only [smul_mul_assoc,one_mul,Matrix.smul_apply,smul_eq_mul] at s
  have nz : (n : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  apply mul_left_cancel₀ nz
  linear_combination s / 4
theorem cross (hn : 3 ≤ n) (k a : Fin n) (M : Mat n)
    (ha : M * conjU (D k) = conjU (D k) * M) (h : good a M)
    (x y : L n) (hh : par x = false) (hy : par y = true) : M x y = 0 := by
  cases hx : x a
  case true => exact h x y (.inr hx) (.inl hy) (by grind)
  by_cases e : a = k
  · subst a
    exact first hn k M ha h x y hx hy hh
  let w := f a (f k x)
  have hw : w a = true := by simp [w,f,LiWangW_flipBit,e,hx]
  have hp : par w = false := by simp [w,f,par_flip,hh]
  have r := rowZero k a M ha h w y (.inr hw) hy hp
  rw [Matrix.mul_apply,Finset.sum_eq_single x] at r
  · have ne : conjU (D k) w x ≠ 0 := by
      rw [← Atrans,Matrix.transpose_apply]
      exact Aedge k a x e
    exact (mul_eq_zero.mp r).resolve_left ne
  · intro j _ hj
    by_cases b : conjU (D k) w j = 0
    · rw [b,zero_mul]
    have pj := (Apar k b).trans hp
    obtain ⟨i,rfl⟩ := Asupp k b
    have hi : a ≠ i := by
      rintro rfl
      apply hj
      change LiWangW_flipBit _ (LiWangW_flipBit _ (LiWangW_flipBit _ (LiWangW_flipBit _ x))) = x
      rw [LW.comm k, LW.inv,LW.inv]
    have t : f i (f k w) a = true := by simp [f,LiWangW_flipBit,hi,e,hw]
    rw [h _ _ (.inr t) (.inl hy) (by grind),mul_zero]
  · simp

theorem cross' (hn : 3 ≤ n) (k a : Fin n) (M : Mat n)
    (ha : M * conjU (D k) = conjU (D k) * M) (h : good a M)
    (x y : L n) (hh : par x = true) (hy : par y = false) : M x y = 0 := by
  have t := congrArg Matrix.transpose ha.symm
  simp only [Matrix.transpose_mul,Atrans] at t
  exact cross hn k a Mᵀ t (fun u v hu hv e => h v u hv hu (Ne.symm e)) y x hy hh
end LW

-- Subtract the common scalar, then recover the physical operator.
namespace LW
variable {n : ℕ}
theorem scalar (hn : 3 ≤ n) (k a : Fin n) (M : Mat n)
    (ha : M * conjU (D k) = conjU (D k) * M)
    (hb : M * conjU (X k) = conjU (X k) * M) (h : good a M) :
    ∃ c : ℂ, M = c • (1 : Mat n) := by
  let t := f k (fun _ => false)
  have ht : par t = true := by
    rw [show t = LiWangW_flipBit k (fun _ => false) from rfl, par_flip]
    simp [par]
  let c := M t t
  let N := M - c • (1 : Mat n)
  have odd : ∀ x y, par x = true → par y = true → N x y = 0 := by
    intro x y hx hy
    by_cases e : x = y
    · subst y
      simp [N,c,diagOdd k a M ha h x t hx ht]
    simp [N,e,h x y (.inl hx) (.inl hy) e]
  have commB : N * conjU (X k) = conjU (X k) * N := by
    simp [N,sub_mul,mul_sub,hb]
  refine ⟨c,sub_eq_zero.mp ?_⟩
  change N = 0
  ext x y
  change N x y = 0
  cases hx : par x <;> cases hy : par y
  · exact evenZero hn k N commB odd x y hx hy
  · have e : x ≠ y := by grind
    simp [N,e,cross hn k a M ha h x y hx hy]
  · have e : x ≠ y := by grind
    simp [N,e,cross' hn k a M ha h x y hx hy]
  · exact odd x y hx hy

theorem recover (hn : 3 ≤ n) (M : Mat n) (c : ℂ) (h : conjU M = c • (1 : Mat n)) :
    M = (c / n) • (1 : Mat n) := by
  have e := congrArg (fun N : Mat n => U n * N * U n) h
  change U n * (U n * M * U n) * U n = U n * (c • (1 : Mat n)) * U n at e
  rw [← mul_assoc, ← mul_assoc,square,mul_assoc, square] at e
  simp [square] at e
  have nz : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  ext x y
  have g := congrArg (fun N : Mat n => N x y) e
  simp only [Matrix.smul_apply,smul_eq_mul] at g ⊢
  field_simp
  apply mul_left_cancel₀ nz
  linear_combination g

theorem stable (hn : 3 ≤ n) (a : Fin n) :
    LiWangW_strongestSubset (Finset.univ \ cell a false false) := by
  intro k E H
  have mem (x : L n) (hx : keep a x) : x ∈ Finset.univ \ cell a false false := by
    simp [cell]
    unfold keep at hx
    grind
  have g : good a (conjU (lift k E)) := by
    intro x y hx hy e
    rw [overlap]
    exact H x (mem x hx) y (mem y hy) e
  obtain ⟨c,hc⟩ := scalar hn k a _ (commutes _ _ (liftD k E)) (commutes _ _ (liftX k E)) g
  have eq := recover hn _ c hc
  refine ⟨c / n, ?_⟩
  intro u v
  let ins := LiWangW_insertBit k false
  have dr (x : BL k) : drop k (ins x) = x := by
    funext j
    simp [drop,ins,LiWangW_insertBit,j.property]
  have atK (x : BL k) : ins x k = false := by simp [ins,LiWangW_insertBit]
  have inj : Function.Injective ins := Function.LeftInverse.injective dr
  have e := congrArg (fun N : Mat n => N (ins u) (ins v)) eq
  simpa [lift, atK,dr,Matrix.one_apply,inj.eq_iff] using e
end LW

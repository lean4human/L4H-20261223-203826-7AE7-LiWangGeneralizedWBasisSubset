import Target
import ParityW

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  let a : Fin n := ⟨0,by omega⟩
  let i : Fin n := ⟨1,by omega⟩
  exact ⟨_,LW.size hn a i (by simp [a,i]), LW.stable hn a⟩

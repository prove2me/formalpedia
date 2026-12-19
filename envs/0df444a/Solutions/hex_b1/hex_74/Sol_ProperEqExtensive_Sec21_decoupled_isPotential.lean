-- Prove2me | solution 1 for ProperEqExtensive.Sec21.decoupled_isPotential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:10:42.957885+00:00
-- url     : https://prove2.me/submissions/59eed37d-5a70-45b5-9dd5-668369a9e456

import Mathlib
import Theorems.hex_f0.hex_1e.Thm_ProperEqExtensive_Sec21_U_eq_ip_uvec

namespace ProperEqExtensive.DIP

open ProperEqExtensive

theorem main (Γ : EFG) (hdec : ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) :
    Γ.IsPotential := by
  classical
  let pt : (∀ i, ↥((Γ.T i).pure)) → Γ.Profile := fun s j => (s j : Fin (Γ.T j).m → ℝ)
  refine ⟨fun s => ∑ j, Γ.U j (pt s), fun i s a => ?_⟩
  have hpt : pt (Function.update s i a) = Function.update (pt s) i (a : Fin (Γ.T i).m → ℝ) := by
    funext j
    by_cases h : j = i
    · subst h; simp [pt]
    · simp [pt, Function.update_of_ne h]
  show Γ.U i (pt (Function.update s i a)) - Γ.U i (pt s) =
    ∑ j, Γ.U j (pt (Function.update s i a)) - ∑ j, Γ.U j (pt s)
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hz : ∑ j ∈ Finset.univ.erase i,
      (Γ.U j (pt (Function.update s i a)) - Γ.U j (pt s)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    rw [hpt, (Sec21.U_eq_ip_uvec Γ j _ (pt s j)).2, (Sec21.U_eq_ip_uvec Γ j (pt s) (pt s j)).2,
      hdec j (Function.update (pt s) i (a : Fin (Γ.T i).m → ℝ)) (pt s),
      Function.update_of_ne hji]
    ring
  rw [hz, add_zero]

end ProperEqExtensive.DIP

open ProperEqExtensive in
theorem solution (Γ : EFG) (hdec : ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) :
    Γ.IsPotential :=
  ProperEqExtensive.DIP.main Γ hdec

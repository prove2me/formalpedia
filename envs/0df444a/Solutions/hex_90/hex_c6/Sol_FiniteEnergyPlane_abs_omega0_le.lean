-- Prove2me | solution 1 for FiniteEnergyPlane.abs_omega0_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T16:04:13.237051+00:00
-- url     : https://prove2.me/submissions/8cf24936-e261-47d8-be3c-4b36ebd50a98

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib



namespace FiniteEnergyPlane

theorem gbflx_abs_j0_le {n : ℕ} (u : V n) (k : Fin (2 * (n + 1))) : |j0 u k| ≤ ‖u‖ := by
  unfold j0
  split_ifs
  · rw [abs_neg]; exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm u _)
  · exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm u _)

theorem gbflx_abs_omega0_le {n : ℕ} (u v : V n) : |omega0 u v| ≤ (2 * n + 2) * ‖u‖ * ‖v‖ := by
  unfold omega0 dot
  calc |∑ k, j0 u k * v k| ≤ ∑ k, |j0 u k * v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (2 * (n + 1)), ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul (gbflx_abs_j0_le u k)
          ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm v _)) (abs_nonneg _)
          (norm_nonneg _)
    _ = (2 * n + 2) * ‖u‖ * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {n : ℕ} (u v : V n) : |omega0 u v| ≤ (2 * n + 2) * ‖u‖ * ‖v‖ :=
  gbflx_abs_omega0_le u v

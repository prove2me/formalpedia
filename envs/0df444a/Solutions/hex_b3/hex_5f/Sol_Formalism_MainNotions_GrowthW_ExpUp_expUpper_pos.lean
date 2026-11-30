-- Prove2me | solution 1 for Formalism.MainNotions.GrowthW.ExpUp.expUpper_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:32:05.129137+00:00
-- url     : https://prove2.me/submissions/eda65de6-eb4e-4166-bb3a-5c9655c14be3

import Definitions.hex_4c.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_Growth
import Definitions.hex_ff.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_ExpUpper
import Theorems.hex_b7.hex_1a.Thm_Formalism_MainNotions_GrowthW_ExpUp_hsN_le
import Theorems.hex_98.hex_65.Thm_Formalism_MainNotions_GrowthW_ExpUp_one_le_hsN_exp
import Theorems.hex_1f.hex_02.Thm_Formalism_MainNotions_GrowthW_ExpUp_height_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GrowthW Formalism.MainNotions.GrowthW.ExpUp
open Formalism.MainNotions.GrowthW
variable {m : ℕ}
namespace Formalism.MainNotions.GrowthW.ExpUp
theorem _root_.solution (m : ℕ) (hm : 0 < m) : ∃ C D : ℝ, 0 < D ∧ ∀ X : Matrix (Fin m) (Fin m) ℂ, SUpper X →
    1 + hsN X ≤ C * hsN (NormedSpace.exp X) ^ D := by
  obtain ⟨A, hA, hH⟩ := height_bound hm m
  refine ⟨1 + m * A, (((m + 1) ^ m : ℕ) : ℝ), by positivity, fun X hX => ?_⟩
  have hE : 1 ≤ hsN (NormedSpace.exp X) := one_le_hsN_exp hm hX
  have hEp : 1 ≤ hsN (NormedSpace.exp X) ^ ((m + 1) ^ m) := one_le_pow₀ hE
  have hX' : hsN X ≤ m * (A * hsN (NormedSpace.exp X) ^ ((m + 1) ^ m)) :=
    hsN_le X (mul_nonneg hA (pow_nonneg (by linarith) _)) (fun i j => hH X hX i j (by
      have := j.isLt
      omega))
  rw [Real.rpow_natCast]
  have hq : (1 + (m : ℝ) * A) * hsN (NormedSpace.exp X) ^ ((m + 1) ^ m) =
      hsN (NormedSpace.exp X) ^ ((m + 1) ^ m) + (m : ℝ) * (A * hsN (NormedSpace.exp X) ^ ((m + 1) ^ m)) := by
    ring
  rw [hq]
  linarith
end Formalism.MainNotions.GrowthW.ExpUp

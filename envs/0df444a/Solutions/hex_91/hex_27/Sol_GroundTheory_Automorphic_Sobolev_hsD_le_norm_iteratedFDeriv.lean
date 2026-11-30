-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.hsD_le_norm_iteratedFDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:59.28786+00:00
-- url     : https://prove2.me/submissions/352cec89-9f89-45dd-82e6-b0f128c17fa9

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_c1.hex_a8.Thm_GroundTheory_Automorphic_Sobolev_norm_dT_le
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_19.hex_68.Thm_GroundTheory_Automorphic_Sobolev_norm_ev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (k : ℕ) (f : 𝔼 → ℂ) (x : 𝔼) :
    hsD k f x ≤ (n : ℝ) ^ k * ‖iteratedFDeriv ℝ k f x‖ := by
  set T := iteratedFDeriv ℝ k f x
  have h1 : ∀ J : Fin k → Fin n, ‖pdT J f x‖ ≤ ‖T‖ := fun J ↦ by
    calc ‖pdT J f x‖ ≤ ‖T‖ * ∏ l, ‖ev (J l)‖ := norm_dT_le f _ x
      _ = ‖T‖ := by simp [norm_ev]
  have h2 : ∑ J : Fin k → Fin n, ‖pdT J f x‖ ^ 2 ≤ ((n : ℝ) ^ k * ‖T‖) ^ 2 := by
    calc ∑ J : Fin k → Fin n, ‖pdT J f x‖ ^ 2 ≤ ∑ _J : Fin k → Fin n, ‖T‖ ^ 2 :=
          Finset.sum_le_sum fun J _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h1 J) 2
      _ = (n : ℝ) ^ k * ‖T‖ ^ 2 := by simp
      _ ≤ ((n : ℝ) ^ k) ^ 2 * ‖T‖ ^ 2 := by
          gcongr
          have : ((n ^ k : ℕ) : ℝ) ≤ ((n ^ k : ℕ) : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos (n ^ k) with h | h
            · simp [h]
            · have : (1 : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := by exact_mod_cast h
              nlinarith
          exact_mod_cast this
      _ = ((n : ℝ) ^ k * ‖T‖) ^ 2 := by ring
  rw [hsD]
  calc Real.sqrt (∑ J : Fin k → Fin n, ‖pdT J f x‖ ^ 2)
      ≤ Real.sqrt (((n : ℝ) ^ k * ‖T‖) ^ 2) := Real.sqrt_le_sqrt h2
    _ = (n : ℝ) ^ k * ‖T‖ := Real.sqrt_sq (by positivity)
end GroundTheory.Automorphic.Sobolev

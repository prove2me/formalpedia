-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.norm_pderiv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:10:49.445427+00:00
-- url     : https://prove2.me/submissions/6ca1b3b0-ba0b-4369-b689-f0202b3aeafa

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_c1.hex_a8.Thm_GroundTheory_Automorphic_Sobolev_norm_dT_le
import Theorems.hex_d8.hex_fc.Thm_GroundTheory_Automorphic_Sobolev_norm_mdir
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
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
theorem _root_.solution (f : 𝔼 → ℂ) (α : Fin n → ℕ) (x : 𝔼) :
    ‖pderiv α f x‖ ≤ ‖iteratedFDeriv ℝ (mabs α) f x‖ := by
  calc ‖pderiv α f x‖ ≤ ‖iteratedFDeriv ℝ (mabs α) f x‖ * ∏ l, ‖mdir α l‖ :=
        norm_dT_le f (mdir α) x
    _ = ‖iteratedFDeriv ℝ (mabs α) f x‖ := by simp [norm_mdir]
end GroundTheory.Automorphic.Sobolev

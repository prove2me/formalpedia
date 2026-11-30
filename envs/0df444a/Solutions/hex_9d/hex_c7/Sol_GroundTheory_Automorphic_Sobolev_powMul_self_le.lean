-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.powMul_self_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:58.936122+00:00
-- url     : https://prove2.me/submissions/0f3581df-a143-448e-9f0f-02e01ff0e9d0

import Mathlib
import Definitions.hex_1e.hex_cb.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoSeries
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Definitions.hex_97.hex_39.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoelliptic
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
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {s i q : ℕ} (h : i + q ≤ s) : (s : ℝ) ^ i * (q : ℝ) ^ q ≤ (s : ℝ) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ q = 0 := by omega
    simp
  · have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    calc (s : ℝ) ^ i * (q : ℝ) ^ q ≤ (s : ℝ) ^ i * (s : ℝ) ^ q := by
          gcongr; exact_mod_cast (by omega : q ≤ s)
      _ = (s : ℝ) ^ (i + q) := by rw [pow_add]
      _ ≤ (s : ℝ) ^ s := pow_le_pow_right₀ hs' h
end GroundTheory.Automorphic.Sobolev

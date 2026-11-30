-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sum_filter_antidiagonal_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:42:04.014637+00:00
-- url     : https://prove2.me/submissions/dc7dfb4d-f26e-4662-827d-ccb4454b8add

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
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
theorem _root_.solution {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (k : ℕ) :
    ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1), r ^ ij.1 ≤ 2 * r := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp only [lt_self_iff_false, if_false, add_zero, Nat.succ_pos, if_true]
  have h1r : 0 < 1 - r := by linarith
  have hg : ∑ i ∈ range k, r ^ i ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ h1r, geom_sum_mul_neg]
    linarith [pow_nonneg hr0 k]
  calc ∑ i ∈ range k, r ^ (i + 1) = r * ∑ i ∈ range k, r ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ r * (1 / (1 - r)) := by gcongr
    _ ≤ 2 * r := by
        rw [mul_one_div, div_le_iff₀ h1r]; nlinarith
end GroundTheory.Automorphic.Sobolev

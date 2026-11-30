-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.l2Norm_finset_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:07:14.530213+00:00
-- url     : https://prove2.me/submissions/31e43985-9718-4464-83f8-c041e99981a8

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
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
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {ι : Type*} (s : Finset ι) (F : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ i ∈ s, MemLp (F i) 2 volume) : l2n (fun x ↦ ∑ i ∈ s, F i x) ≤ ∑ i ∈ s, l2n (F i) := by
  have h := eLpNorm_sum_le (μ := volume) (p := 2) (s := s) (f := F) (fun i hi ↦ (hF i hi).1)
    one_le_two
  have e : (fun x ↦ ∑ i ∈ s, F i x) = ∑ i ∈ s, F i := by
    funext x; simp [Finset.sum_apply]
  simp only [l2n]
  rw [e, ← ENNReal.toReal_sum fun i hi ↦ (hF i hi).eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i hi ↦ (hF i hi).eLpNorm_ne_top) h
end GroundTheory.Automorphic.Sobolev

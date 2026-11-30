-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.hsD_mul_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:50:40.19904+00:00
-- url     : https://prove2.me/submissions/4a5e814a-557e-430c-b8cf-e52d402df3ce

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Theorems.hex_65.hex_85.Thm_GroundTheory_Automorphic_Sobolev_hsD_mul_le
import Theorems.hex_4b.hex_15.Thm_GroundTheory_Automorphic_Sobolev_hsD_sub_const
import Theorems.hex_ba.hex_ac.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sub
import Theorems.hex_5c.hex_13.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sub
import Theorems.hex_5a.hex_e9.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sub
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_62.hex_06.Thm_GroundTheory_Automorphic_Sobolev_hsD_zero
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
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {f g : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ)
    (x : 𝔼) :
    hsD k (fun y ↦ f y * g y - f x * g y) x ≤
      ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
        (k.choose ij.1 : ℝ) * hsD ij.1 f x * hsD ij.2 g x := by
  have hf' : ContDiff ℝ ∞ (fun y ↦ f y - f x) := hf.sub contDiff_const
  have e : (fun y ↦ f y * g y - f x * g y) = fun y ↦ (f y - f x) * g y := by
    funext y
    ring
  rw [e]
  refine (hsD_mul_le k hf' hg x).trans (le_of_eq ?_)
  rw [sum_filter]
  refine sum_congr rfl fun ij _ ↦ ?_
  split_ifs with h
  · rw [hsD_sub_const hf _ h]
  · have h0 : ij.1 = 0 := by omega
    rw [h0, hsD_zero]
    simp
end GroundTheory.Automorphic.Sobolev

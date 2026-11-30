-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.prod_inner_mdir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:59:30.637848+00:00
-- url     : https://prove2.me/submissions/0da51997-427e-483d-9b78-a997f0f456c2

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Theorems.hex_5a.hex_02.Thm_GroundTheory_Automorphic_Sobolev_prod_get_eq
import Theorems.hex_68.hex_a0.Thm_GroundTheory_Automorphic_Sobolev_prod_flatMap_eq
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
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (α : Fin n → ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∏ j, inner ℝ ξ (mdir α j) = mpow α ξ := by
  have h1 : ∏ j, inner ℝ ξ (mdir α j) = ∏ k : Fin (mdirList α).length, inner ℝ ξ ((mdirList α).get k) :=
    Fintype.prod_equiv (finCongr (length_mdirList α).symm) _ _ fun j ↦ rfl
  rw [h1, prod_get_eq, mdirList, prod_flatMap_eq, mpow, Fin.prod_univ_def]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [List.map_replicate, List.prod_replicate, EuclideanSpace.inner_single_right]
  simp
end GroundTheory.Automorphic.Sobolev

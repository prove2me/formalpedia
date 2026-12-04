-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RestT.IsOpFam.adjoint_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:03:09.137218+00:00
-- url     : https://prove2.me/submissions/f24eb8bb-51e4-4c49-863a-4db860dcd564

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
import Theorems.hex_81.hex_d9.Thm_GlobalTheory_CompanionTheory_RestT_ext_of_hom
import Theorems.hex_73.hex_45.Thm_GlobalTheory_CompanionTheory_RestT_eq_zero_of_hom
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RestT
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)} {A : X → X → (H →L[ℂ] H)}
namespace GlobalTheory.CompanionTheory.RestT
namespace IsOpFam
theorem _root_.solution [CompleteSpace H] (hA : IsOpFam δ ρ A) (hi : IsIsotypic δ ρ) (hδ : IsIrrUnitary δ)
    (hρ : IsUnitaryRep ρ) (y ξ : X) : ContinuousLinearMap.adjoint (A y ξ) = A ξ y := by
  refine ext_of_hom hi fun T hT x => ?_
  refine sub_eq_zero.1 (eq_zero_of_hom hi fun T' hT' x' => ?_)
  rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, hA y ξ T' hT' x', hA ξ y T hT x,
    inner_smul_left, inner_smul_right, inner_eq_be hδ hρ hT hT' x y, inner_eq_be hδ hρ hT hT' ξ x',
    inner_conj_symm]
  ring
end IsOpFam
end GlobalTheory.CompanionTheory.RestT

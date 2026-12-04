-- Prove2me | solution 1 for GlobalTheory.ZH.exists_mem_basicOpen_of_geometric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:58:25.174679+00:00
-- url     : https://prove2.me/submissions/1f433e17-1e9b-4029-a552-7338c2d0c5e0

import Mathlib
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_33.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EndoLbIsoSymmetryHypothesisExtendNormalModelStatement
import Definitions.hex_29.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaModelRelAmpleAndPrincipalAbelianLocusStatement
import Definitions.hex_9c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaDividedByConstantNonvanishingFibresStatement
import Definitions.hex_3d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionsPowLineBundleFromLocalBasisStatement
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnPowerOfLocalBasesStatement
import Definitions.hex_91.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnifPullbackOfUnifRing
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValFGeneric
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_1c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleMatrixChangeOfSpanEq
import Definitions.hex_ea.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjSpaceMapOfLocalSectionsNoCommonZeroStatement
import Definitions.hex_aa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosedImmersionProjSpaceOfSectionsStatement
import Definitions.hex_66.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsImmersionProjSpaceOfLocalLinearChangeStatement
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_11.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyOfFourPropertiesGroupScheme
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
  {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω} {U₀ : M.Z.Opens} {EE : M.Lat S.J}
namespace GlobalTheory.ZH
theorem _root_.solution {X : Scheme.{0}} {J I : Type} {U : I → X.Opens} (σ : J → ∀ j, Γ(X, U j))
    (x : X) (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (g : Sp K ⟶ X), (∀ w, g w = x) → ∃ i j, valF g _ (σ i j) ≠ 0) :
    ∃ i j, x ∈ X.basicOpen (σ i j) := by
  let k : Type := X.residueField x
  let K : Type := AlgebraicClosure k
  let g : Sp K ⟶ X := spMap (algebraMap k K) ≫ X.fromSpecResidueField x
  have hg : ∀ w, g w = x := fun w => (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply _ _)
  obtain ⟨i, j, hij⟩ := h K g hg
  have hU : ⊤ ≤ g ⁻¹ᵁ U j := by
    by_contra h0
    exact hij (dif_neg h0)
  have := (le_preimage_basicOpen_iff g hU (σ i j)).2 (Ne.isUnit hij) (x := IsLocalRing.closedPoint K) trivial
  exact ⟨i, j, hg (IsLocalRing.closedPoint K) ▸ this⟩
end GlobalTheory.ZH

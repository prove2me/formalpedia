-- Prove2me | solution 1 for GlobalTheory.SS.AmpCub.ample
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:07:58.752546+00:00
-- url     : https://prove2.me/submissions/619bab87-7a1d-401d-b9fe-baf13754738b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueGeneratorExtendDiscreteValuationRing
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsHasProjectiveDimensionLEOfResidueField
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsPrincipalMapAwayOfHasProjectiveDimensionLE
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniqueFactorizationMonoidOfIsRegularRingOfIsLoca
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_7e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSecValueIsUnit
import Definitions.hex_cd.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVarietyStatement
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_9f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSabExtension
import Definitions.hex_f2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNonzeroLocusEqOfIsAffineOpen
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAmpleCubSpFibre
import Theorems.hex_d7.hex_f7.Thm_GlobalTheory_SS_AmpCub_square
import Theorems.hex_7b.hex_a2.Thm_GlobalTheory_SS_AmpCub_pt_transl
import Theorems.hex_ee.hex_3a.Thm_GlobalTheory_SS_AmpCub_nonempty_preimage
import Theorems.hex_46.hex_3c.Thm_GlobalTheory_AmpleStabFinite_cls_pw
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_15.hex_f8.Thm_GlobalTheory_EndOnTorsion_IsLocus_exists_sec
import Theorems.hex_35.hex_5d.Thm_GlobalTheory_NoBasePoint_exists_section_mem
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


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
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.AmpCub
open GlobalTheory.CechPic GlobalTheory.TripleExt GlobalTheory.EndOnTorsion GlobalTheory.AmpleStabFinite GlobalTheory.AbLaw
variable {k : Type} [Field k] {H : Over (Sp k)} [GrpObj H] [IsCommMonObj H]
namespace GlobalTheory.SS.AmpCub
theorem _root_.solution [IsAlgClosed k] [LocallyOfFiniteType H.hom] [IsIntegral H.left] [H.left.IsSeparated] {L : LB H.left}
    (hL : L.IsLB) (hc : cubeCls (x3 H) (cls L hL) = 0) {W : H.left.Opens} (hW : IsLocus (cls L hL) W)
    (ha : IsAffineOpen W) (hne : (W : Set H.left).Nonempty) (x : H.left) :
    ∃ s : LB.Sec (pw L (2 : ℕ)), x ∈ Out.nonzeroLocus s ∧ IsAffineOpen (Out.nonzeroLocus s) := by
  have iso : ∀ f : H ≅ H, IsIso f.hom.left := fun f => inferInstanceAs (IsIso ((Over.forget _).map f.hom))
  have isoι : IsIso (ι[H]).left := inferInstanceAs (IsIso ((Over.forget _).map ι[H]))
  have pl : ∀ f : H.left ⟶ H.left, IsLocus (CechPic.pull f (cls L hL)) (f ⁻¹ᵁ W) := fun f => by
    obtain ⟨s, rfl⟩ := hW.exists_sec hL
    exact ⟨_, pull_isLB hL _, secPull s f, rfl, nonzeroLocus_secPull _ _⟩
  have key : ∀ (y : 𝟙_ (Over (Sp k)) ⟶ H) (p : Sp k), ∃ s : LB.Sec (pw L (2 : ℕ)),
      y.left p ∈ Out.nonzeroLocus s ∧ IsAffineOpen (Out.nonzeroLocus s) := by
    intro y p
    have := iso (transl y)
    obtain ⟨σ, hσ, hm⟩ := NoBasePoint.exists_section_mem H.hom
      ((transl y).hom.left ⁻¹ᵁ W ⊓ ((ι[H]).left ≫ (transl y).hom.left) ⁻¹ᵁ W)
      (nonempty_preirreducible_inter (TopologicalSpace.Opens.isOpen _) (TopologicalSpace.Opens.isOpen _)
        (nonempty_preimage _ hne) (nonempty_preimage _ hne))
    let a : 𝟙_ (Over (Sp k)) ⟶ H := Over.homMk σ hσ
    have hl := (pl (transl a).hom.left).add (pl (transl a⁻¹).hom.left)
    rw [square hc a, ← cls_pw hL] at hl
    obtain ⟨s, hs⟩ := hl.exists_sec
    have := iso (transl a)
    have := iso (transl a⁻¹)
    refine ⟨s, hs.ge ⟨?_, ?_⟩, ?_⟩
    · have e : y ≫ (transl a).hom = a ≫ (transl y).hom := by rw [pt_transl, pt_transl, _root_.mul_comm]
      exact (congrArg (fun q => q.left p ∈ W) e).mpr (hm p).1
    · have e : y ≫ (transl a⁻¹).hom = a ≫ ι[H] ≫ (transl y).hom := by
        rw [← Category.assoc, pt_transl, pt_transl, _root_.mul_comm]; rfl
      exact (congrArg (fun q => q.left p ∈ W) e).mpr (hm p).2
    · exact (congrArg IsAffineOpen hs).mpr ((ha.preimage _).inf (ha.preimage _))
  have : JacobsonSpace H.left := LocallyOfFiniteType.jacobsonSpace H.hom
  obtain ⟨z, hz, hcl⟩ := nonempty_inter_closedPoints (Z := closure {x}) ⟨x, subset_closure rfl⟩
    isClosed_closure.isLocallyClosed
  obtain ⟨s, hs, hs'⟩ := key (Over.homMk (pointOfClosedPoint H.hom z hcl) (pointOfClosedPoint_comp H.hom z hcl))
    (IsLocalRing.closedPoint k)
  have hs₁ : z ∈ Out.nonzeroLocus s := (congrArg (· ∈ Out.nonzeroLocus s) (pointOfClosedPoint_apply H.hom z hcl _)).mp hs
  exact ⟨s, (specializes_iff_mem_closure.2 hz).mem_open (TopologicalSpace.Opens.isOpen _) hs₁, hs'⟩
end GlobalTheory.SS.AmpCub

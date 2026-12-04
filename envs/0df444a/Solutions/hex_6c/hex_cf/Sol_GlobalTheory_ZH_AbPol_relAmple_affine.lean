-- Prove2me | solution 1 for GlobalTheory.ZH.AbPol.relAmple_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:52:58.600752+00:00
-- url     : https://prove2.me/submissions/44e68bbe-3da7-4883-bdb4-8aa506710b03

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_ee.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EndoLbIsoSymmetryHypothesisExtendNormalModel
import Definitions.hex_9b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsChartUnit
import Definitions.hex_bc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoExtendOfNormalBase
import Definitions.hex_ab.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KTrivOfKTrivNonemptyOpenNormalCharZeroStatement
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_08.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaModelRelAmpleAndPrincipalAbelianLocus
import Theorems.hex_31.hex_fc.Thm_GlobalTheory_ZH_AbPol_relAmple_of_densePart
import Theorems.hex_70.hex_67.Thm_GlobalTheory_ZH_AbPol_cls_generic
import Theorems.hex_f8.hex_07.Thm_GlobalTheory_ZH_AbPol_isNormalScheme_opens
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_f6.hex_69.Thm_GlobalTheory_ZH_EndoExtend_flat_pt
import Theorems.hex_6c.hex_7b.Thm_GlobalTheory_ZH_EndoExtend_isPreimmersion_pt
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_grpObj_geometricallyIntegral_of_smooth
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.AbPol
open GlobalTheory.CechPic
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} (Q : ZHPre ρ M U₀)
namespace GlobalTheory.ZH.AbPol
theorem _root_.solution [IsLocallyNoetherian M.Z] (hO : S.Over₀ M U₀) {EE : M.Lat S.J} (hs : Q.SecO EE) (hA : Q.Ab)
    (V : M.Z.Opens) (hV : IsAffineOpen V) (hne : (V : Set M.Z).Nonempty) (hab : (V : Set M.Z) ⊆ abLocus Q.G)
    (b : Matrix S.J S.J Ω) (hb : ∀ z ∈ V, EE.E z = Submodule.span (M.O z) (Set.range b)) :
    RelAmple (Over.mk (Q.G.hom ∣_ V)) (Q.L.L.pull (Q.G.hom ⁻¹ᵁ V).ι) := by
  obtain ⟨O, τ, hO', hτ, h, -, ha⟩ := hs V b hV hb
  have := Q.semi.smooth
  have := Q.semi.geomConnected
  have := grpObj_geometricallyIntegral_of_smooth _ Q.G
  have sq := (isPullback_morphismRestrict Q.G.hom V).flip
  have : Smooth (Over.mk (Q.G.hom ∣_ V)).hom := inferInstanceAs (Smooth (Q.G.hom ∣_ V))
  have : GeometricallyIntegral (Over.mk (Q.G.hom ∣_ V)).hom :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) sq ‹_›
  have : IsProper (Over.mk (Q.G.hom ∣_ V)).hom := by
    have := hA.2 V hab
    change IsProper (Q.G.hom ∣_ V)
    rw [← sq.isoPullback_hom_snd]
    infer_instance
  have hr : Set.range M.pt ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact (top_le_preimage_iff _ _).1 (M.top_le_preimage_pt hne)
  let j : Sp Ω ⟶ V := IsOpenImmersion.lift V.ι M.pt hr
  have hj : j ≫ V.ι = M.pt := IsOpenImmersion.lift_fac _ _ _
  have sqj := (IsOpenImmersion.isPullback_lift_id M.pt V.ι hr).flip
  have : IsPreimmersion j :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion) sqj (EndoExtend.isPreimmersion_pt M)
  have : Flat j := MorphismProperty.of_isPullback (P := @Flat) sqj (EndoExtend.flat_pt M)
  have : IsDominant (j ≫ V.ι) := hj ▸ M.isDominant_pt
  have : IsDominant j := IsDominant.of_comp_of_isOpenImmersion j V.ι
  have he : eSec Q.G ≫ Q.G.hom = 𝟙 _ := Over.w _
  have : IsIntegral (pullback (Q.G.hom ∣_ V) j) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback (Q.G.hom ∣_ V) j)
  refine relAmple_of_densePart j (isNormalScheme_opens hO.normal V) (Over.mk (Q.G.hom ∣_ V))
    (sq.lift (V.ι ≫ eSec Q.G) (𝟙 _) (by rw [Category.assoc, he, Category.id_comp]; exact Category.comp_id _))
    (sq.lift_snd _ _ _) (pull_isLB Q.L.isLB _) hO' (N := S.N) (one_le_two.trans S.N_ge) (ha hab) ?_
  refine cls_generic Q hO.ne (Q.G.hom ⁻¹ᵁ V).ι (pullback.fst (Q.G.hom ∣_ V) j) (pullback.snd _ _) ?_ b O τ hO' hτ h
  rw [Category.assoc, sq.w, pullback.condition_assoc, hj]
end GlobalTheory.ZH.AbPol

-- Prove2me | solution 1 for GlobalTheory.PreLift.exists_lift_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:29:02.13785+00:00
-- url     : https://prove2.me/submissions/f400dbb0-a1c3-45ad-8c3a-455bd4e28c69

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_22.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIsPullDegCompOfInjective
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricDataComparePolarisedUpToFunction
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily
import Definitions.hex_73.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LiftThreeOverMapComp
import Definitions.hex_bc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselSmoothSectionLiftStatement
import Definitions.hex_7a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationRescaleEvenBimultExistsStatement
import Definitions.hex_eb.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaleIsPullDeg
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3f.hex_86.Thm_GlobalTheory_CoordToExt_c_add
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_5c.hex_ee.Thm_GlobalTheory_GeneratorLaw_constr_basis
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_30.hex_b2.Thm_GlobalTheory_GtCoordCompare_c_add
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_05.hex_dc.Thm_GlobalTheory_T_hensel_smooth_section_lift
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.PreLift
namespace GlobalTheory.PreLift
theorem _root_.solution (R₁ R : Type) [CommRing R₁] [IsDomain R₁] [IsLocalRing R₁] [IsNoetherianRing R₁] [CommRing R]
    [IsDomain R] [IsLocalRing R] (hR₁ : IsAdicComplete (maximalIdeal R₁) R₁) (π : R₁ →+* R)
    (hπ : Function.Surjective π) (D : DegPre R) (P : PolAV (Sp R₁)) (i : D.P.A.left ⟶ P.A.left)
    (gp : IsGrpPullback D.P.A P.A (spMap π) i) :
    ∃ c : D.X → (𝟙_ (Over (Sp R₁)) ⟶ P.A), (∀ a b, c (a + b) = padd P.A (c a) (c b)) ∧
      ∀ x, (D.c x).left ≫ i = spMap π ≫ (c x).left := by
  letI := P.isAb.comm
  haveI := P.smoothDim
  have hsm : Smooth P.A.hom := SmoothOfRelativeDimension.smooth P.g P.A.hom
  have hx₀ : ∀ x, ((D.c x).left ≫ i) ≫ P.A.hom = spMap π := fun x => by
    rw [Category.assoc, gp.1.w, ← Category.assoc, Over.w]
    exact Category.id_comp _
  choose s hs₁ hs₂ using fun x => GlobalTheory.T.hensel_smooth_section_lift R₁ R hR₁ π hπ P.A hsm _ (hx₀ x)
  let sec : D.X → (𝟙_ (Over (Sp R₁)) ⟶ P.A) := fun x => Over.homMk (s x) (hs₁ x)
  let bs := Module.Free.chooseBasis ℤ D.X
  let f : D.X →ₗ[ℤ] Additive (𝟙_ (Over (Sp R₁)) ⟶ P.A) := bs.constr ℤ fun j => Additive.ofMul (sec (bs j))
  refine ⟨fun x => (f x).toMul, fun a b => ?_, ?_⟩
  · show Additive.toMul (f (a + b)) = _
    rw [map_add]; rfl
  let T := 𝟙_ (Over (Sp R))
  let q : Over.mk (T.hom ≫ spMap π) ⟶ 𝟙_ (Over (Sp R₁)) := Over.homMk (spMap π) (by
    show spMap π ≫ 𝟙 _ = 𝟙 _ ≫ spMap π
    rw [Category.comp_id, Category.id_comp])
  let h₁ : D.X → (Over.mk (T.hom ≫ spMap π) ⟶ P.A) := fun x =>
    Over.homMk ((D.c x).left ≫ i) ((hx₀ x).trans (Category.id_comp _).symm)
  let F₁ : D.X →+ Additive (Over.mk (T.hom ≫ spMap π) ⟶ P.A) :=
    AddMonoidHom.mk' (fun x => Additive.ofMul (h₁ x)) fun a b => by
      show h₁ (a + b) = h₁ a * h₁ b
      refine Over.OverMorphism.ext ?_
      rw [gp.2 T (D.c a) (D.c b) _ _ rfl rfl]
      show (D.c (a + b)).left ≫ i = _
      rw [D.c_add]
      rfl
  let F₂ : D.X →+ Additive (Over.mk (T.hom ≫ spMap π) ⟶ P.A) :=
    AddMonoidHom.mk' (fun x => Additive.ofMul (q ≫ (f x).toMul)) fun a b => by
      show q ≫ Additive.toMul (f (a + b)) = (q ≫ Additive.toMul (f a)) * (q ≫ Additive.toMul (f b))
      rw [map_add, toMul_add, MonObj.comp_mul]
  have hF : F₁ = F₂ := by
    refine AddMonoidHom.toIntLinearMap_injective (bs.ext fun j => ?_)
    show Additive.ofMul (h₁ (bs j)) = Additive.ofMul (q ≫ Additive.toMul (f (bs j)))
    have e : f (bs j) = Additive.ofMul (sec (bs j)) := bs.constr_basis ℤ _ j
    rw [e]
    refine congrArg Additive.ofMul (Over.OverMorphism.ext ?_)
    exact (hs₂ (bs j)).symm
  intro x
  have := congrArg (fun φ => (Additive.toMul (φ x)).left) hF
  exact this
end GlobalTheory.PreLift

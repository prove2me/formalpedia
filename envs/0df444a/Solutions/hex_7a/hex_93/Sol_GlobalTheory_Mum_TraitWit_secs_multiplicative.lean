-- Prove2me | solution 1 for GlobalTheory.Mum.TraitWit.secs_multiplicative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T23:01:32.791791+00:00
-- url     : https://prove2.me/submissions/b43fb18e-a288-4d3b-84da-a3ac118e4b12

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Theorems.hex_75.hex_37.Thm_GlobalTheory_Mum_TraitWit_traitReg_secK
import Theorems.hex_bb.hex_56.Thm_GlobalTheory_Mum_TraitWit_isProjOver_weierstrass
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_e2.hex_44.Thm_GlobalTheory_MultiplicativeReduction_isElliptic_generic
import Theorems.hex_23.hex_da.Thm_GlobalTheory_MultiplicativeReduction_isProper_pullback_snd
import Theorems.hex_5a.hex_ca.Thm_GlobalTheory_MultiplicativeReduction_isSemiAbelian_and_specialFibre
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f1.hex_a2.Thm_GlobalTheory_WeierstrassCurve_exists_smoothLocus
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0a.hex_55.Thm_GlobalTheory_exists_grpObj_smoothLocus
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum
attribute [instance] UCover.grp UCover.comm
attribute [instance] Secs.grp
open GlobalTheory.Mum.TraitWit
variable {X Y Y' : Scheme.{0}}
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
namespace GlobalTheory.Mum.TraitWit
theorem _root_.solution (M : Modif (PowerSeries ℚ)) :
    ∃ (G₀ : Over (Sp (PowerSeries ℚ))) (_ : GrpObj G₀) (_ : IsSemiAbelian G₀)
      (_ : IsProper ((Over.pullback (jK (PowerSeries ℚ))).obj G₀).hom)
      (L : LB ((Over.pullback M.π).obj G₀).left) (_ : L.IsLB)
      (S : Secs M ((Over.pullback M.π).obj G₀) L (pullback.fst ((Over.pullback M.π).obj G₀).hom M.gp))
      (i : splitTorus (Sp (ResidueField (PowerSeries ℚ))) ℤ ≅ S.Y), IsMonHom i.hom ∧
        (∀ a, TraitReg M _ L (S.s a)) ∧ TraitReg M _ L S.θ := by
  obtain ⟨W, hW⟩ : ∃ W : _root_.WeierstrassCurve (PowerSeries ℚ), W = ⟨1, 0, 0, PowerSeries.X, 0⟩ := ⟨_, rfl⟩
  obtain ⟨U, hU, hsm, hqc, hgi⟩ := GlobalTheory.WeierstrassCurve.exists_smoothLocus _ W
  have hs : Smooth (U.ι ≫ GlobalTheory.WeierstrassCurve.toSpec W) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨_, _, -, hmul⟩ := GlobalTheory.exists_grpObj_smoothLocus _ W U hU hs hgi
  obtain ⟨hG, i, hi⟩ := GlobalTheory.MultiplicativeReduction.isSemiAbelian_and_specialFibre W hW U hU hs hgi hqc hmul
  obtain ⟨N, c, _, hc⟩ := isProjOver_weierstrass W
  let G₀ := Over.mk (U.ι ≫ GlobalTheory.WeierstrassCurve.toSpec W)
  have : Smooth G₀.hom := hs
  have him : IsImmersion (U.ι ≫ c) := inferInstance
  have hE : (W.map (algebraMap _ (FractionRing (PowerSeries ℚ)))).IsElliptic :=
    hW ▸ GlobalTheory.MultiplicativeReduction.isElliptic_generic
  refine ⟨G₀, inferInstance, hG, GlobalTheory.MultiplicativeReduction.isProper_pullback_snd W U hU _
    (by rw [← _root_.WeierstrassCurve.map_Δ]; exact hE.isUnit.ne_zero), _, LB.isLB_pull (GlobalTheory.ProjSpace.O1_isLB _ N) _,
    @constSecs _ _ _ _ _ M G₀ _ _ N (U.ι ≫ c) him (by rw [Category.assoc, hc]; rfl) _ _ _ (isGrpPullback_pullback _ M.π) _,
    i, hi, fun a => traitReg_secK _ _ _ _, traitReg_secK _ _ _ _⟩
end GlobalTheory.Mum.TraitWit

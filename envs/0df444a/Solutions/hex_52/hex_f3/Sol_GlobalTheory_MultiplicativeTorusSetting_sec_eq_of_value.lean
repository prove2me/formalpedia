-- Prove2me | solution 1 for GlobalTheory.MultiplicativeTorusSetting.sec_eq_of_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:23.093967+00:00
-- url     : https://prove2.me/submissions/735a6e05-b0ff-4ea3-a0a8-68931459a51d

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_98.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SplitTorusGenCubical
import Definitions.hex_53.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSemiAbelianPolarised
import Definitions.hex_d6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SurjectiveAppTopOfInjective
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianAndTqOfIsGt
import Definitions.hex_d3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRankOneNonproperPowerSeries
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_23.hex_f1.Thm_GlobalTheory_Exist_CubicalExtension_app_injective_generic
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_49.hex_61.Thm_GlobalTheory_PsiEvenPull_app_injective_generic
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_regular
import Theorems.hex_49.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_sub
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_03.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_principalPolarisation_exists_unique_section
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.MultiplicativeTorusSetting
namespace GlobalTheory.MultiplicativeTorusSetting
theorem _root_.solution (hT : SecTwistSt) {V : Type} [CommRing V] [IsDomain V]
    (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of V)} [Flat p]
    {d : A.A.left ⟶ X} (hd : IsPullback d A.A.hom p (jK V)) {L : LB X} (hL : L.IsLB) (hw : LBIso A.L (L.pull d))
    (e : Spec (CommRingCat.of (FractionRing V)) ⟶ A.A.left) (he : e ≫ A.A.hom = 𝟙 _) (s s' : LB.Sec L)
    (z : Spec (CommRingCat.of (FractionRing V))) (j : L.ι) (hj : (e ≫ d) z ∈ L.U j)
    (hu : IsUnit (gs (e ≫ d) z _ (s.f j))) (h : gs (e ≫ d) z _ (s.f j) = gs (e ≫ d) z _ (s'.f j)) (i : L.ι) :
    s.f i = s'.f i := by
  obtain ⟨w, hw⟩ := hw
  obtain ⟨b, hb⟩ := principalPolarisation_exists_unique_section hT A
  have key : ∀ s : LB.Sec L, ∃ a : FractionRing V, ∀ (Z : Scheme.{0}) (r : Z ⟶ A.A.left) (z : Z) j k,
      d (r z) ∈ L.U j → r z ∈ A.L.U k → gs (r ≫ d) z _ (s.f j) =
        (gw w r z j k).val * (cst (r ≫ A.A.hom) z a * gs r z _ (b.f k)) := fun s => by
    obtain ⟨t, ht⟩ := sec_pull_down ((isGen_iff w).1 hw) hL A.isLB s
    obtain ⟨a, ha, -⟩ := hb t
    refine ⟨a, fun Z r z j k h₁ h₂ => ?_⟩
    rw [ht Z r z j k h₁ h₂, ha k, gs_mul _ _ _ h₂, gs_constFn _ _ _ _ h₂]
  obtain ⟨a, ha⟩ := key s
  obtain ⟨a', ha'⟩ := key s'
  obtain ⟨k, hk⟩ := exists_chart A.isLB (e z)
  rw [ha _ e z j k hj hk] at hu h
  rw [ha' _ e z j k hj hk, Units.mul_right_inj,
    (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu)).mul_left_inj, he] at h
  obtain rfl : a = a' := by
    by_contra hne
    have r := cst_regular (𝟙 (Spec (CommRingCat.of (FractionRing V)))) z (sub_ne_zero.2 hne)
    rw [cst_sub, h, sub_self] at r
    exact not_isLeftRegular_zero r
  refine Exist.CubicalExtension.app_injective_generic hd (L.U i) (fn_ext fun y hy => ?_)
  obtain ⟨k, hk⟩ := exists_chart A.isLB y
  exact (gs_pull (𝟙 _) d y _ hy _).trans ((ha _ (𝟙 _) y i k hy hk).trans
    ((ha' _ (𝟙 _) y i k hy hk).symm.trans (gs_pull (𝟙 _) d y _ hy _).symm))
end GlobalTheory.MultiplicativeTorusSetting

-- Prove2me | solution 1 for GlobalTheory.MultiplicativeTorusSetting.exists_gen_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:46:07.664391+00:00
-- url     : https://prove2.me/submissions/6e6bf33c-360a-4c34-ad14-279d561a3b3d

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
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a7.hex_4e.Thm_GlobalTheory_UU_pullIso_isGen
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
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
variable {X Y Z : Scheme.{0}} {L : LB X}
namespace GlobalTheory.MultiplicativeTorusSetting
theorem _root_.solution (hL : L.IsLB) (s : LB.Sec L) (h : ∀ j, ∀ y ∈ L.U j, IsUnit (gs (𝟙 X) y _ (s.f j))) :
    ∃ t : LB.Gen (L.pull (𝟙 X)), t.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) (J), Good L z J →
      (val (L := L) (φ := fun _ : PUnit => 𝟙 X) (ε := fun _ => 1) t r z J).val = gs r z _ (s.f (J r)) := by
  obtain ⟨s', hs'⟩ := sec_pull_down ((isGen_iff _).1 (pullIso_isGen hL (𝟙 X))) hL (pull_isLB hL _) s
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) j, r z ∈ L.U j →
      gs r z _ (s'.f fun _ => j) = gs r z _ (s.f j) := fun Z r z j hj => by
    have e := hs' Z r z j (fun _ => j) hj (mem_pull.2 hj)
    have a : gw (pullIso L (𝟙 X)) r z j (fun _ => j) = 1 := gm_self (pull_isLB hL _) r z (mem_pull.2 hj)
    rw [a, Units.val_one, _root_.one_mul, Category.comp_id] at e
    exact e.symm
  have hu : ∀ k, IsUnit (s'.f k) := fun k => X.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => by
    have e := (congrArg IsUnit (key _ (𝟙 X) y (k PUnit.unit) (mem_pull.1 hy))).mpr (h _ y (mem_pull.1 hy))
    rw [gs_eq _ _ _ (show (𝟙 X : X ⟶ X) y ∈ _ from hy)] at e
    exact e
  refine ⟨⟨fun j => (hu j).unit⟩, fun i j => Units.ext (s'.compat i j), fun Z r z J hJ => ?_⟩
  rw [val_of _ r z J (fun _ => J r) (fun _ => by rw [Category.comp_id])]
  exact (gs_unit r z _ (mem_pull.2 (hJ r)) _).symm.trans (key Z r z _ (hJ r))
end GlobalTheory.MultiplicativeTorusSetting

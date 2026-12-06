-- Prove2me | solution 1 for GlobalTheory.LocDescent.gs_eq_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:30:52.015376+00:00
-- url     : https://prove2.me/submissions/6df41d9d-1239-4f59-932e-a8c044670bf7

import Mathlib
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_61.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeUnitStalkDataGerm
import Definitions.hex_7b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionDescentFlatSurjectiveQuasiCompact
import Theorems.hex_ad.hex_ea.Thm_GlobalTheory_LocDescent_gs_comp_stalkMap
import Theorems.hex_69.hex_94.Thm_GlobalTheory_LocDescent_stalkMap_fromSpecStalk_injective
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.LocDescent
namespace GlobalTheory.LocDescent
theorem _root_.solution {Z Y : Scheme.{0}} (g₁ g₂ : Z ⟶ Y) (z : Z) (U : Y.Opens) (h₁ : g₁ z ∈ U) (h₂ : g₂ z ∈ U)
    (a : Γ(Y, U)) (h : gs (Z.fromSpecStalk z ≫ g₁) (closedPoint (Z.presheaf.stalk z)) U a =
      gs (Z.fromSpecStalk z ≫ g₂) (closedPoint (Z.presheaf.stalk z)) U a) : gs g₁ z U a = gs g₂ z U a := by
  have e : Z.fromSpecStalk z (closedPoint (Z.presheaf.stalk z)) = z := Scheme.fromSpecStalk_closedPoint
  have H : ∀ y : Z, y = z → gs g₁ y U a = gs g₂ y U a → gs g₁ z U a = gs g₂ z U a := by
    rintro _ rfl h
    exact h
  have m : ∀ (g : Z ⟶ Y) (y : Z), y = z → g z ∈ U → g y ∈ U := by
    rintro g _ rfl h
    exact h
  exact H _ e (stalkMap_fromSpecStalk_injective z ((gs_comp_stalkMap _ g₁ _ U (m g₁ _ e h₁) a).symm.trans
    (h.trans (gs_comp_stalkMap _ g₂ _ U (m g₂ _ e h₂) a))))
end GlobalTheory.LocDescent

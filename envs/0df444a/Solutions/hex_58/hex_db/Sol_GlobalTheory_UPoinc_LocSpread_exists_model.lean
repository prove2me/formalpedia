-- Prove2me | solution 1 for GlobalTheory.UPoinc.LocSpread.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:18:59.484583+00:00
-- url     : https://prove2.me/submissions/eba7ad0b-f1d8-427a-abb0-f4aa05368e87

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitIntCastStalkIff
import Theorems.hex_d1.hex_95.Thm_GlobalTheory_UPoinc_LocSpread_exists_affine_subset
import Theorems.hex_62.hex_09.Thm_GlobalTheory_UPoinc_LocSpread_exists_spread
import Theorems.hex_f9.hex_35.Thm_GlobalTheory_UPoinc_LocSpread_exists_model_of_subring
import Theorems.hex_96.hex_9a.Thm_GlobalTheory_UPoinc_LocSpread_spMap_inclusion_comp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_68.hex_d6.Thm_GlobalTheory_Ex_ThetaDescent_exists_spread
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_fe.Thm_GlobalTheory_GenericConnected_exists_spread
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_0c.hex_14.Thm_GlobalTheory_SecSpread_exists_spread
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_a7.hex_79.Thm_GlobalTheory_SpreadGeneric_exists_spread
import Theorems.hex_0e.hex_61.Thm_GlobalTheory_StalkLimit_exists_spread
import Theorems.hex_67.hex_ab.Thm_GlobalTheory_UPoinc_UOver_exists_spread
import Theorems.hex_ea.hex_43.Thm_GlobalTheory_UPoinc_exists_pol_baseChange
import Theorems.hex_02.hex_73.Thm_GlobalTheory_UPoinc_exists_uOver_finiteType
import Theorems.hex_e9.hex_84.Thm_GlobalTheory_UPoinc_uOver_baseChange_iff
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_81.hex_bd.Thm_GlobalTheory_ZH_RatModel_ringOn_anti
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.LocSpread
set_option backward.isDefEq.respectTransparency false
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {w : M.Z}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
namespace GlobalTheory.UPoinc.LocSpread
theorem _root_.solution {Xo : Moduli D l} {c : Coeff l} (hc : ∀ n : ℤ, n ≠ 0 → IsUnit (n : M.O w)) {V : M.Z.Opens}
    (hw : w ∈ V) (u : Sp (ratHull (M.ringOn V)) ⟶ Xo.XF c) :
    ∃ (U : M.Z.Opens) (h : M.ringOn V ≤ M.ringOn U) (P : PolAV (Sp (M.ringOn U))), U ≤ V ∧ IsAffineOpen U ∧ w ∈ U ∧
      UOver Xo c P (toRat (M.ringOn U)) (spMap (Subalgebra.inclusion (ratHull_mono h)).toRingHom ≫ u) := by
  obtain ⟨R, P₀, ⟨t, ht⟩, h₀⟩ :=
    exists_uOver_finiteType (spMap (Subalgebra.inclusion (ratHull_le_O hc hw)).toRingHom ≫ u)
  obtain ⟨U₁, h₁, f₁, m₁, s₁⟩ := exists_affine_subset hw (s := (fun a : R => ((a : M.O w) : Ω)) '' t)
    (t.finite_toSet.image _) (by rintro _ ⟨a, -, rfl⟩; exact (a : M.O w).2)
  obtain ⟨P₁, H₁⟩ := exists_model_of_subring (RatModel.ringOn_le_O m₁) h₀ ht s₁
  rw [← spMap_inclusion_comp (ratHull_mono (RatModel.ringOn_anti (M := M) h₁)) (ratHull_le_O hc m₁)] at H₁
  obtain ⟨U₂, h₂, f₂, m₂, H₂⟩ := exists_spread hc f₁ m₁ H₁
  rw [spMap_inclusion_comp] at H₂
  obtain ⟨P₂, φ₂, hφ₂, hL₂⟩ := exists_pol_baseChange P₁
    (spMap (Subalgebra.inclusion (RatModel.ringOn_anti (M := M) h₂)).toRingHom)
  exact ⟨U₂, RatModel.ringOn_anti (h₂.trans h₁), P₂, h₂.trans h₁, f₂, m₂, (uOver_baseChange_iff hφ₂ hL₂ _).2 H₂⟩
end GlobalTheory.UPoinc.LocSpread

-- Prove2me | solution 1 for GlobalTheory.UPoinc.exists_uOver_ratPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:02:50.044765+00:00
-- url     : https://prove2.me/submissions/952e3c85-70be-46fa-b5f6-c8f745150997

import Mathlib
import Definitions.hex_c6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOverIff
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_57.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPolAVFiniteTypeSubring
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRatPointOfFiniteType
import Theorems.hex_e9.hex_84.Thm_GlobalTheory_UPoinc_uOver_baseChange_iff
import Theorems.hex_ea.hex_43.Thm_GlobalTheory_UPoinc_exists_pol_baseChange
import Theorems.hex_02.hex_73.Thm_GlobalTheory_UPoinc_exists_uOver_finiteType
import Theorems.hex_30.hex_96.Thm_GlobalTheory_UPoinc_exists_ratPoint
import Theorems.hex_67.hex_ab.Thm_GlobalTheory_UPoinc_UOver_exists_spread
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_68.hex_d6.Thm_GlobalTheory_Ex_ThetaDescent_exists_spread
import Theorems.hex_4a.hex_50.Thm_GlobalTheory_FieldModel_HasModel_sup
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_fe.Thm_GlobalTheory_GenericConnected_exists_spread
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_40.hex_65.Thm_GlobalTheory_SS_FrobField_Good_sup
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_0c.hex_14.Thm_GlobalTheory_SecSpread_exists_spread
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_a7.hex_79.Thm_GlobalTheory_SpreadGeneric_exists_spread
import Theorems.hex_0e.hex_61.Thm_GlobalTheory_StalkLimit_exists_spread
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
attribute [instance] UTrait.ring UTrait.dom UTrait.loc
namespace GlobalTheory.UPoinc
theorem _root_.solution (Xo : Moduli D l) (c : Coeff l) (x : Xo.XF c) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : ArithBase ℤ Ω) (R : Subalgebra ℤ Ω), R.FG ∧ (∀ z : Ω, ∃ a ∈ R, ∃ b ∈ R, z = a / b) ∧
      ∃ (P : PolAV (Sp R)) (u : Sp (ratHull R) ⟶ Xo.XF c), UOver Xo c P (toRat R) u ∧
        ∀ w, (spMap (ratHull R).val.toRingHom ≫ u) w = x := by
  obtain ⟨Ω, _, hb, R₀, f₀, fr, u, hu⟩ := exists_ratPoint Xo c x
  obtain ⟨R₁, P₁, f₁, h₁⟩ := exists_uOver_finiteType (spMap (ratHull R₀).val.toRingHom ≫ u)
  have f₁' : (subalgebraOfSubring R₁).FG := (Subalgebra.fg_iff_finiteType _).2 f₁
  let R := R₀ ⊔ subalgebraOfSubring R₁
  have frR : ∀ R' : Subalgebra ℤ Ω, R₀ ≤ R' → ∀ z : Ω, ∃ a ∈ R', ∃ b ∈ R', z = a / b := fun R' h z =>
    let ⟨a, ha, b, hb, e⟩ := fr z
    ⟨a, h ha, b, h hb, e⟩
  have pt : ∀ (R' : Subalgebra ℤ Ω) (h : R₀ ≤ R'), spMap (ratHull R').val.toRingHom ≫
      spMap (Subalgebra.inclusion (ratHull_mono h)).toRingHom ≫ u = spMap (ratHull R₀).val.toRingHom ≫ u := fun R' h => by
    rw [← Category.assoc, ← Spec.map_comp]; rfl
  let τ : R₁ →+* R := (Subalgebra.inclusion (le_sup_right : subalgebraOfSubring R₁ ≤ R)).toRingHom
  obtain ⟨P, φ, hφ, hL⟩ := exists_pol_baseChange P₁ (spMap τ)
  obtain ⟨R', hle, f', h'⟩ := UOver.exists_spread (f₀.sup f₁') (frR R le_sup_left) (P := P)
    (u := spMap (Subalgebra.inclusion (ratHull_mono (le_sup_left : R₀ ≤ R))).toRingHom ≫ u)
    (by rw [pt R le_sup_left]; exact (uOver_baseChange_iff hφ hL _).2 h₁)
  obtain ⟨P', φ', hφ', hL'⟩ := exists_pol_baseChange P (spMap (Subalgebra.inclusion hle).toRingHom)
  refine ⟨Ω, _, hb, R', f', frR R' (le_sup_left.trans hle), P', _, (uOver_baseChange_iff hφ' hL' _).2 h', fun w => ?_⟩
  rw [← hu w, ← pt R le_sup_left, ← Category.assoc, ← Spec.map_comp]
  rfl
end GlobalTheory.UPoinc

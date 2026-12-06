-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Hgt.scale_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:35.746264+00:00
-- url     : https://prove2.me/submissions/5f41fd6d-4fc2-41f4-96c2-ffed1aa31f39

import Mathlib
import Definitions.hex_d7.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtCount
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparate
import Definitions.hex_9f.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CompactBound
import Theorems.hex_e0.hex_49.Thm_GlobalTheory_ThK_Dbl_Hgt_nnnorm_nat
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_26.hex_ad.Thm_GlobalTheory_SmoothForms_denom_global


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
open scoped NNReal ENNReal TensorProduct Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.Dbl.Hgt
theorem _root_.solution {ρ : (AF F)ˣ} (r1 : ∀ w, ‖evInf F w ρ‖₊ = 2⁻¹) (r2 : ∀ v, evFin F v ρ = 1) (ν : (AF F)ˣ) {R : ℝ≥0} (hR : 1 ≤ R)
    (h1 : ∀ w, ‖evInf F w ν‖₊ ≤ R) (h2 : ∀ v, ‖evFin F v ν‖₊ ≤ 1) (hf : (Function.mulSupport fun v => ‖evFin F v ν‖₊).Finite) {i : ℕ}
    (h : R ^ Fintype.card (InfinitePlace F) ≤ 2 ^ i * ((∏ w, ‖evInf F w ν‖₊) * ∏ᶠ v, ‖evFin F v ν‖₊)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2 ^ i ∧ (∀ w, ‖evInf F w (m * ρ.1 ^ (2 * i) * (ν⁻¹).1)‖ ≤ 1) ∧
      ∀ v, ‖evFin F v (m * ρ.1 ^ (2 * i) * (ν⁻¹).1)‖ ≤ 1 := by
  classical
  set D := R ^ Fintype.card (InfinitePlace F) with hD
  have D0 : 0 < D := by positivity
  have hP : ∏ w, ‖evInf F w ν‖₊ ≤ D := Finset.prod_le_pow_card _ _ _ fun w _ => h1 w
  have hQ : ∏ᶠ v, ‖evFin F v ν‖₊ ≤ 1 := finprod_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') h2
  have n0 : ∀ v, 0 < ‖evFin F v ν‖₊ := fun v => nnnorm_pos.2 (ν.isUnit.map _).ne_zero
  obtain ⟨m, m0, hm, hv⟩ := GlobalTheory.SmoothForms.denom_global (fun v => ‖evFin F v ν‖₊⁻¹) (fun v => (one_le_inv₀ (n0 v)).2 (h2 v))
    (by rwa [Function.mulSupport_fun_inv])
  have a1 : 1 ≤ 2 ^ i * ∏ᶠ v, ‖evFin F v ν‖₊ := le_of_mul_le_mul_left
    ((mul_one D).trans_le (h.trans ((mul_le_mul_right (mul_le_mul_left hP _) _).trans_eq (mul_left_comm _ _ _)))) D0
  have hm' : (m : ℝ≥0) ≤ 2 ^ i := by
    rw [finprod_inv_distrib] at hm
    exact hm.trans (inv_le_of_inv_le₀ (by positivity) ((inv_le_iff_one_le_mul₀' (by positivity)).2 a1))
  refine ⟨m, m0, by exact_mod_cast hm', fun w => ?_, fun v => ?_⟩
  · have a2 : ∏ w, ‖evInf F w ν‖₊ ≤ ‖evInf F w ν‖₊ * D := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
      exact mul_le_mul_right ((Finset.prod_le_pow_card _ _ _ fun w _ => h1 w).trans
        (pow_le_pow_right₀ hR (Finset.card_le_univ _))) _
    have a3 : 1 ≤ 2 ^ i * ‖evInf F w ν‖₊ := le_of_mul_le_mul_left
      ((mul_one D).trans_le (h.trans ((mul_le_mul_right (mul_le_mul' a2 hQ) _).trans_eq (by ring)))) D0
    have a4 : ‖evInf F w ν‖₊⁻¹ ≤ 2 ^ i := (inv_le_iff_one_le_mul₀ (nnnorm_pos.2 (ν.isUnit.map _).ne_zero)).2 a3
    rw [← coe_nnnorm, NNReal.coe_le_one]
    rw [map_mul, map_mul, map_pow, map_natCast, map_units_inv, nnnorm_mul, nnnorm_mul, nnnorm_pow, nnnorm_inv, nnnorm_nat, r1]
    refine (mul_le_mul' (mul_le_mul_left hm' _) a4).trans_eq ?_
    rw [inv_pow, two_mul, pow_add]; field_simp
  · rw [map_mul, map_mul, map_pow, map_natCast, map_units_inv, r2, one_pow, mul_one]
    exact hv v _ (nnnorm_inv _).le
end GlobalTheory.ThK.Dbl.Hgt

-- Prove2me | solution 1 for GlobalTheory.SiegSep.hasQ_expo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:20:44.547517+00:00
-- url     : https://prove2.me/submissions/8b18bf0d-86df-4def-802d-c38ab1b491a0

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleOfSl2Action
import Definitions.hex_f4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruence
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_72.hex_c0.Thm_GlobalTheory_SiegQ_cth_eq
import Theorems.hex_6b.hex_15.Thm_GlobalTheory_SiegQ_good_unitPart
import Theorems.hex_9f.hex_cf.Thm_GlobalTheory_SiegQ_hasQ_tc
import Theorems.hex_09.hex_e9.Thm_GlobalTheory_SiegQ_norm_qv_lt
import Theorems.hex_92.hex_cb.Thm_GlobalTheory_SiegQ_tc_zero
import Theorems.hex_82.hex_51.Thm_GlobalTheory_SiegQ_unitPart_zero_ne
import Theorems.hex_2e.hex_46.Thm_GlobalTheory_Sieg_Per_cth_eq
import Theorems.hex_f8.hex_25.Thm_GlobalTheory_Sieg_Per_expo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.SiegSep
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ
namespace GlobalTheory.SiegSep
theorem _root_.solution (c M a b : ℕ) (hM : 0 < M) (ha : a < M) (hadm : admitted c ![(a : ℚ) / M, (b : ℚ) / M]) :
    ∃ A : ℕ → ℂ, HasQ M (fun τ => sg c ![(a : ℚ) / M, (b : ℚ) / M] τ * ee (-((expo c M a : ℂ) / M) * (τ : ℂ))) A ∧
      A 0 ≠ 0 := by
  have hc : 0 < c := by have := hadm.1; omega
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set ζ : ℂ := ee (1 / (M : ℂ)) with hζ
  have hprim : IsPrimitiveRoot ζ M := by
    have := Complex.isPrimitiveRoot_exp M hM.ne'
    rwa [hζ, ee, mul_one_div]
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hv : ‖ζ ^ b‖ = 1 := by rw [norm_pow, hprim.norm'_eq_one hM.ne', one_pow]
  have hne : M ∣ c * a → (ζ ^ b) ^ c ≠ 1 := by
    rintro ⟨k, hk⟩ h
    rw [← pow_mul, hprim.pow_eq_one_iff_dvd] at h
    obtain ⟨l, hl⟩ := h
    refine hadm.2.2 ⟨⟨k, ?_⟩, ⟨l, ?_⟩⟩
    · have : (c : ℚ) * a = M * k := by exact_mod_cast hk
      simp only [Matrix.cons_val_zero, Int.cast_natCast]
      field_simp
      linear_combination -this
    · have : (b : ℚ) * c = M * l := by exact_mod_cast hl
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_natCast]
      field_simp
      linear_combination -this
  have hK : Good (IntermediateField.adjoin ℚ {ζ}).toSubfield.toSubring (unitPart c M a (ζ ^ b)) := by
    set K := IntermediateField.adjoin ℚ {ζ}
    have m1 : ζ ^ b ∈ K := pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) b
    have m2 : (1 - (ζ ^ b) ^ c)⁻¹ ∈ K := inv_mem (sub_mem (one_mem K) (pow_mem m1 c))
    exact good_unitPart hc hM ha hv m1 (inv_mem m1 : _ ∈ K)
      (fun _ => (mul_mem (pow_mem (sub_mem (one_mem K) m1) _) m2 : _ ∈ K)) fun _ h => ⟨hne h, m2⟩
  refine ⟨tc (unitPart c M a (ζ ^ b)), ?_, ?_⟩
  · have e : (fun τ : ℍ => sg c ![(a : ℚ) / M, (b : ℚ) / M] τ *
        ee (-((expo c M a : ℂ) / M) * (τ : ℂ))) = fun τ => unitPart c M a (ζ ^ b) (qv M τ) := by
      funext τ
      have hz0 : qv M τ ≠ 0 := Complex.exp_ne_zero _
      have e1 : ee τ = qv M τ ^ M := by
        rw [ee, qv, ← Complex.exp_nat_mul]; congr 1; field_simp
      have e2 : ee (pt ![(a : ℚ) / M, (b : ℚ) / M] τ) = qv M τ ^ a * ζ ^ b := by
        rw [hζ, ee, ee, qv, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        simp only [pt, Matrix.cons_val_one, Matrix.cons_val_zero]
        push_cast
        ring
      have e3 : ee (-((expo c M a : ℂ) / M) * (τ : ℂ)) = qv M τ ^ (-expo c M a) := by
        rw [ee, qv, ← Complex.exp_int_mul]
        congr 1
        push_cast
        ring
      rw [sg, e1, e2, e3, cth_eq hM ha hv (norm_qv_lt hM τ) hz0, zpow_neg]
      have := zpow_ne_zero (expo c M a) hz0
      field_simp
    rw [e]
    exact hasQ_tc hK.1 hM
  · rw [tc_zero]
    exact unitPart_zero_ne hc hM ha (pow_ne_zero _ hζ0) hne
end GlobalTheory.SiegSep

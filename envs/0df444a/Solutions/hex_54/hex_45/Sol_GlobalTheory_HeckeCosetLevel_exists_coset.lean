-- Prove2me | solution 1 for GlobalTheory.HeckeCosetLevel.exists_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:02:50.88922+00:00
-- url     : https://prove2.me/submissions/1754cc65-b7a3-4ce3-bc2b-3f4720ce4f8f

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_ef.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeProductInvariant
import Theorems.hex_97.hex_bb.Thm_GlobalTheory_HeckeCosetLevel_mem_Gamma_of_mul
import Theorems.hex_52.hex_ac.Thm_GlobalTheory_HeckeCosetLevel_sigma_diag_mod
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.HeckeCosetLevel
namespace GlobalTheory.HeckeCosetLevel
theorem _root_.solution (M q : ℕ) (hM : 0 < M) (hq : q.Prime) (hqM : Nat.Coprime q M) (σ : SL(2, ℤ))
    (hσ : (en σ 0 1 : ZMod M) = 0 ∧ (en σ 1 0 : ZMod M) = 0 ∧ (en σ 1 1 : ZMod M) = q)
    (m : Matrix (Fin 2) (Fin 2) ℤ) (hdet : m.det = q) (h00 : (m 0 0 : ZMod M) = 1) (h01 : (m 0 1 : ZMod M) = 0)
    (h10 : (m 1 0 : ZMod M) = 0) (h11 : (m 1 1 : ZMod M) = q) :
    (∃ j < q, ∃ γ ∈ CongruenceSubgroup.Gamma M, m = (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (j * M : ℤ); 0, (q : ℤ)]) ∨
      ∃ γ ∈ CongruenceSubgroup.Gamma M, m = (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1]) := by
  haveI := Fact.mk hq
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  rw [Matrix.det_fin_two] at hdet
  by_cases hdiv : (q : ℤ) ∣ m 0 0 ∧ (q : ℤ) ∣ m 1 0
  · right
    obtain ⟨⟨a', ha⟩, ⟨c', hc⟩⟩ := hdiv
    have hd1 : a' * m 1 1 - m 0 1 * c' = 1 := by
      apply mul_left_cancel₀ hq0
      rw [ha, hc] at hdet; linear_combination hdet
    have hσd : (σ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := σ.2
    let N0 : Matrix (Fin 2) (Fin 2) ℤ := !![a', m 0 1; c', m 1 1] * (σ : Matrix (Fin 2) (Fin 2) ℤ).adjugate
    have hN : N0.det = 1 := by
      simp only [N0, Matrix.det_mul, Matrix.det_adjugate, hσd, Matrix.det_fin_two_of]
      simp [hd1]
    let N : SL(2, ℤ) := ⟨N0, hN⟩
    have hNm : (N : Matrix (Fin 2) (Fin 2) ℤ) * ((σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1]) = m := by
      show N0 * _ = m
      simp only [N0]
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (σ : Matrix (Fin 2) (Fin 2) ℤ).adjugate, Matrix.adjugate_mul, hσd, one_smul,
        Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hc] <;> ring
    obtain ⟨b00, b01, b10, b11⟩ := sigma_diag_mod M q σ hσ
    exact ⟨N, mem_Gamma_of_mul M q hqM N _ m hNm b00 b01 b10 b11 h00 h01 h10 h11, hNm.symm⟩
  · left
    have hMq : ((M : ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact (Nat.Prime.coprime_iff_not_dvd hq).mp hqM
    have hz : ∀ x : ℤ, (q : ℤ) ∣ x ↔ ((x : ℤ) : ZMod q) = 0 := fun x => (ZMod.intCast_zmod_eq_zero_iff_dvd x q).symm
    have hdz : ((m 0 0 : ℤ) : ZMod q) * (m 1 1 : ZMod q) - (m 0 1 : ZMod q) * (m 1 0 : ZMod q) = 0 := by
      have := congrArg (fun x : ℤ => (x : ZMod q)) hdet
      push_cast at this; rw [this]; exact ZMod.natCast_self q
    set a : ZMod q := ((m 0 0 : ℤ) : ZMod q) with ha
    set b : ZMod q := ((m 0 1 : ℤ) : ZMod q) with hb
    set c : ZMod q := ((m 1 0 : ℤ) : ZMod q) with hc
    set d : ZMod q := ((m 1 1 : ℤ) : ZMod q) with hd
    have hac : a ≠ 0 ∨ c ≠ 0 := by
      by_contra hcon; push_neg at hcon
      exact hdiv ⟨(hz _).mpr hcon.1, (hz _).mpr hcon.2⟩
    obtain ⟨t, ht1, ht2⟩ : ∃ t : ZMod q, b = a * t * (M : ZMod q) ∧ d = c * t * (M : ZMod q) := by
      rcases hac with ha0 | hc0
      · refine ⟨b / (a * (M : ZMod q)), ?_, ?_⟩
        · field_simp
        · field_simp; linear_combination hdz
      · by_cases ha0 : a = 0
        · refine ⟨d / (c * (M : ZMod q)), ?_, ?_⟩
          · rw [ha0] at hdz ⊢
            have : b * c = 0 := by linear_combination -hdz
            rcases mul_eq_zero.mp this with h | h
            · rw [h]; ring
            · exact absurd h hc0
          · field_simp
        · refine ⟨b / (a * (M : ZMod q)), ?_, ?_⟩
          · field_simp
          · field_simp; linear_combination hdz
    refine ⟨t.val, ZMod.val_lt t, ?_⟩
    have ht : ((t.val : ℤ) : ZMod q) = t := by simp
    obtain ⟨t1, e1⟩ : (q : ℤ) ∣ m 0 1 - m 0 0 * ((t.val : ℤ) * M) := by
      rw [hz]; push_cast; rw [ZMod.natCast_zmod_val, ← hb, ← ha, ht1]; ring
    obtain ⟨t2, e2⟩ : (q : ℤ) ∣ m 1 1 - m 1 0 * ((t.val : ℤ) * M) := by
      rw [hz]; push_cast; rw [ZMod.natCast_zmod_val, ← hd, ← hc, ht2]; ring
    have hd1 : m 0 0 * t2 - t1 * m 1 0 = 1 := by
      apply mul_left_cancel₀ hq0
      linear_combination hdet - m 0 0 * e2 + m 1 0 * e1
    let N : SL(2, ℤ) := ⟨!![m 0 0, t1; m 1 0, t2], by rw [Matrix.det_fin_two_of]; exact hd1⟩
    have hNm : (N : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((t.val : ℕ) * M : ℤ); 0, (q : ℤ)] = m := by
      show !![m 0 0, t1; m 1 0, t2] * _ = m
      ext i j; fin_cases i <;> fin_cases j <;> simp [-ZMod.natCast_val] <;> first | linear_combination -e1 | linear_combination -e2
    refine ⟨N, mem_Gamma_of_mul M q hqM N _ m hNm (by simp) (by simp) (by simp) (by simp) h00 h01 h10 h11, hNm.symm⟩
end GlobalTheory.HeckeCosetLevel

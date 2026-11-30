-- Prove2me | solution 1 for GlobalTheory.K5.Dense.exists_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:02:27.81216+00:00
-- url     : https://prove2.me/submissions/ecb7ffb7-fdbf-47d1-bc8d-aaf8f04bca98

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_01.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicElementApproximation
import Theorems.hex_36.hex_bd.Thm_GlobalTheory_K5_Dense_exists_near_root
import Theorems.hex_56.hex_1f.Thm_GlobalTheory_K5_Dense_exists_approx
import Theorems.hex_7d.hex_22.Thm_GlobalTheory_K5_Basic_charZero_of_isClo
import Theorems.hex_6e.hex_0b.Thm_GlobalTheory_K5_exists_valuation_isInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
open scoped NNReal
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Dense
namespace GlobalTheory.K5.Dense
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ωl : Type) [Field Ωl] [Algebra (O0 p) Ωl], IsClo p Ωl → ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (j : Ω →+* Ωl) (k : ℕ) (e : Ωl), IsInt p e → IsAlgZp p e → ∃ a : Ω, IsInt p (j a) ∧ Cong p k e (j a) := by
  intro p hp Ωl _ _ hclo Ω _ _ j k e he ⟨P, hP0, hP⟩
  obtain ⟨v, hv, -, hp0, hp1⟩ := exists_valuation_isInt p Ωl hclo
  haveI : CharZero Ωl := Basic.charZero_of_isClo hclo
  have hpne : (p : Ωl) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set φ : ℤ_[p] →+* Ωl := (algebraMap (O0 p) Ωl).comp (algebraMap ℤ_[p] (O0 p)) with hφ
  have hPe : P.eval₂ φ e = 0 := by rwa [aeval_def, eval₂_map] at hP
  have hφint : ∀ x, v (φ x) ≤ 1 := fun x => (hv _).2 isIntegral_algebraMap
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  have hc : φ P.leadingCoeff ≠ 0 := by
    rw [PadicInt.unitCoeff_spec hc0, map_mul, map_pow, map_natCast]
    exact mul_ne_zero ((Units.isUnit _).map φ).ne_zero (pow_ne_zero _ hpne)
  have hvc : 0 < v (φ P.leadingCoeff) := (Valuation.pos_iff v).2 hc
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one
    (a := v (φ P.leadingCoeff) * (v (p : Ωl) ^ k) ^ P.natDegree) (by positivity) hp1
  have hpk : v (p : Ωl) ^ k ≤ 1 := pow_le_one₀ zero_le hp1.le
  have hN' : v (p : Ωl) ^ N < v (φ P.leadingCoeff) :=
    hN.trans_le (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hpk))
  obtain ⟨Q, R, hdeg, hQR⟩ := exists_approx P N
  have hsmall : ∀ y : Ωl, v y ≤ 1 → v ((p : Ωl) ^ N * y) ≤ v (p : Ωl) ^ N := by
    intro y hy
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_right zero_le hy
  have hco : φ P.leadingCoeff = (Q.coeff P.natDegree : Ωl) + (p : Ωl) ^ N * φ (R.coeff P.natDegree) := by
    have := congrArg (fun S => φ (coeff S P.natDegree)) hQR
    simp only [coeff_add, coeff_C_mul, coeff_map, map_add, map_mul, eq_intCast, map_intCast] at this
    rw [map_pow, map_natCast] at this
    exact this
  have hvQ : v (Q.coeff P.natDegree : Ωl) = v (φ P.leadingCoeff) := by
    rw [eq_sub_of_add_eq hco.symm]
    exact Valuation.map_sub_eq_of_lt_left v ((hsmall _ (hφint _)).trans_lt hN')
  have hQ0 : Q.coeff P.natDegree ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, map_zero] at hvQ
    exact hvc.ne hvQ
  have hdeg' : Q.natDegree = P.natDegree := natDegree_eq_of_le_of_coeff_ne_zero hdeg hQ0
  have hRe : v (R.eval₂ φ e) ≤ 1 := by
    rw [eval₂_eq_sum_range]
    refine Valuation.map_sum_le v fun i _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one₀ (hφint _) zero_le (pow_le_one₀ zero_le ((hv _).2 he))
  have hQe : Q.eval₂ (Int.castRingHom Ωl) e = -((p : Ωl) ^ N * R.eval₂ φ e) := by
    rw [hQR, eval₂_add, eval₂_mul, eval₂_C, eval₂_map, map_pow, map_natCast,
      RingHom.ext_int (φ.comp _) (Int.castRingHom Ωl)] at hPe
    exact eq_neg_of_add_eq_zero_left hPe
  obtain ⟨a, ha⟩ := exists_near_root v j e (v (p : Ωl) ^ k) Q (by
    rw [hQe, Valuation.map_neg, leadingCoeff, hdeg', hvQ]
    exact (hsmall _ hRe).trans_lt hN)
  refine ⟨a, (hv _).1 ?_, (e - j a) / (p : Ωl) ^ k, (hv _).1 ?_, ?_⟩
  · rw [show j a = e - (e - j a) by ring]
    exact Valuation.map_sub_le v ((hv _).2 he) (ha.le.trans hpk)
  · rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ ha.le zero_le
  · field_simp
end GlobalTheory.K5.Dense

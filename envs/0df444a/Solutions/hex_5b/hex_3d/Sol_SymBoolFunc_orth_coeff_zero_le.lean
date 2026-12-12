-- Prove2me | solution 1 for SymBoolFunc.orth_coeff_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:54:35.374898+00:00
-- url     : https://prove2.me/submissions/d3c55917-85ed-450c-a7da-2e82597da981

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Theorems.hex_49.hex_73.Thm_SymBoolFunc_model_space_tail

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem rationalCoeff_convolution (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (m : ℕ) :
    ∑ i ∈ range (m + 1), D.coeff i * rationalCoeff N D (m - i) = N.coeff m := by
  have hD' : PowerSeries.constantCoeff (D : PowerSeries ℂ) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  have h : (D : PowerSeries ℂ) * ((N : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹) = N := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hD', mul_one]
  have := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at this
  simpa [rationalCoeff, Polynomial.coeff_coe] using this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem vectorPolynomial_degree_lt (L : ℕ) (v : EuclideanSpace ℂ (Fin L)) :
    (vectorPolynomial L v).degree < L := ofFn_degree_lt _

theorem vectorPolynomial_coeff (L : ℕ) (v : EuclideanSpace ℂ (Fin L)) (i : Fin L) :
    (vectorPolynomial L v).coeff i.val = v i := ofFn_coeff_eq_val_of_lt _ i.isLt

theorem vectorPolynomial_coefficientVector (L : ℕ) (P : ℂ[X]) (hP : P.degree < L) :
    vectorPolynomial L (coefficientVector L P) = P := by
  ext k
  by_cases hk : k < L
  · exact ofFn_coeff_eq_val_of_lt _ hk
  · rw [show (vectorPolynomial L (coefficientVector L P)).coeff k = 0 from
      ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hk),
      coeff_eq_zero_of_degree_lt (hP.trans_le (by exact_mod_cast le_of_not_gt hk))]

theorem coefficientVector_vectorPolynomial (L : ℕ) (v : EuclideanSpace ℂ (Fin L)) :
    coefficientVector L (vectorPolynomial L v) = v := by
  ext i
  exact vectorPolynomial_coeff L v i

theorem norm_sq_coefficientVector (L : ℕ) (P : ℂ[X]) :
    ‖coefficientVector L P‖ ^ 2 = ∑ k ∈ range L, ‖P.coeff k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ‖P.coeff k‖ ^ 2) L

theorem norm_sq_vectorPolynomial (L : ℕ) (v : EuclideanSpace ℂ (Fin L)) :
    ‖v‖ ^ 2 = ∑ k ∈ range L, ‖(vectorPolynomial L v).coeff k‖ ^ 2 := by
  rw [← norm_sq_coefficientVector, coefficientVector_vectorPolynomial]

theorem inner_coefficientVector (L : ℕ) (P Q : ℂ[X]) :
    inner ℂ (coefficientVector L P) (coefficientVector L Q) =
      ∑ k ∈ range L, Q.coeff k * conj (P.coeff k) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Q.coeff k * conj (P.coeff k)) L

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric MeasureTheory
open scoped ComplexConjugate

theorem kernel_ne_zero {a z : ℂ} (h : ‖a‖ * ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h0
  have : conj a * z = 1 := by linear_combination -h0
  have h1 := congrArg norm this
  rw [norm_mul, Complex.norm_conj, norm_one] at h1
  linarith

theorem eval_modelDen_ne {K : ℕ} {a : Fin K → ℂ} {r q : ℝ} (ha : ∀ j, ‖a j‖ ≤ q)
    (hrq : r * q < 1) {z : ℂ} (hz : ‖z‖ ≤ r) : (modelDen a).eval z ≠ 0 := by
  rw [modelDen, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j _
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  apply kernel_ne_zero
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have hq : 0 ≤ q := (norm_nonneg _).trans (ha j)
  calc ‖a j‖ * ‖z‖ ≤ q * r := mul_le_mul (ha j) hz (norm_nonneg _) hq
    _ < 1 := by linarith

theorem eq_of_convolution_eq_le (D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (a b : ℕ → ℂ) (M : ℕ)
    (h : ∀ m ≤ M, ∑ i ∈ range (m + 1), D.coeff i * a (m - i) =
      ∑ i ∈ range (m + 1), D.coeff i * b (m - i)) : ∀ m ≤ M, a m = b m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hm' := h m hm
    rw [sum_range_succ', sum_range_succ'] at hm'
    have hrest : ∑ i ∈ range m, D.coeff (i + 1) * a (m - (i + 1)) =
        ∑ i ∈ range m, D.coeff (i + 1) * b (m - (i + 1)) := by
      apply sum_congr rfl; intro i hi
      have := mem_range.mp hi
      rw [ih (m - (i + 1)) (by omega) (by omega)]
    rw [hrest, Nat.sub_zero] at hm'
    exact mul_left_cancel₀ hD (add_left_cancel hm')

theorem natDegree_modelDen {K : ℕ} (a : Fin K → ℂ) (ha0 : ∀ j, a j ≠ 0) :
    (modelDen a).natDegree = K := by
  have hf : ∀ j, (1 - C (conj (a j)) * X).natDegree = 1 := by
    intro j
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;>
      rw [natDegree_C_mul_X _ (by simpa using ha0 j)]
    simp
  rw [modelDen, natDegree_prod _ _ fun j _ ↦ by
    intro h; have := hf j; rw [h, natDegree_zero] at this; exact zero_ne_one this]
  simp [hf]

/-- Vectors orthogonal to the multiples of `𝒟₁` in `𝒫_N` have a small constant coefficient:
`|g(0)|² ≤ (4/3) 16^K q^N ‖g‖²` (proof of Lemma `lem:divisible-completion`). -/
theorem orth_coeff_zero_le__sol {K : ℕ} {q : ℝ} (hq : 1 / 4 ≤ q) (hq1 : q < 1)
    (a : Fin K → ℂ) (haq : ∀ j, ‖a j‖ ≤ q) (ha0 : ∀ j, a j ≠ 0) {N : ℕ} (hN : K ≤ N)
    (haN : 16 ^ K * q ^ N ≤ 1 / 4)
    (w : EuclideanSpace ℂ (Fin (N + 1)))
    (hw : w ∈ (polynomialMultipleSpace (N + 1) (modelDen a))ᗮ) :
    ‖w 0‖ ^ 2 ≤ 4 / 3 * (16 ^ K * q ^ N) * ‖w‖ ^ 2 := by
  set D := modelDen a with hDdef
  set P := vectorPolynomial (N + 1) w with hP
  have hDdeg : D.natDegree = K := natDegree_modelDen a ha0
  have hPdeg : P.natDegree ≤ N := by
    by_cases hP0 : P = 0
    · rw [hP0, natDegree_zero]; exact Nat.zero_le _
    · have := (natDegree_lt_iff_degree_lt hP0).mpr (vectorPolynomial_degree_lt (N + 1) w)
      omega
  have hPcoeff_gt : ∀ k, N < k → P.coeff k = 0 := fun k hk ↦
    coeff_eq_zero_of_natDegree_lt (by omega)
  -- orthogonality to `𝒟₁ X^j`
  have horth : ∀ j ≤ N - K, ∑ k ∈ range (N + 1), P.coeff k * conj ((D * X ^ j).coeff k) = 0 := by
    intro j hj
    have hdeg : (D * X ^ j).degree < ((N + 1 : ℕ) : WithBot ℕ) := by
      refine degree_le_natDegree.trans_lt ?_
      have : (D * X ^ j).natDegree ≤ K + j := natDegree_mul_le.trans (by simp [hDdeg])
      exact_mod_cast (show (D * X ^ j).natDegree < N + 1 by omega)
    have hmem : coefficientVector (N + 1) (D * X ^ j) ∈
        polynomialMultipleSpace (N + 1) (modelDen a) := by
      change D ∣ vectorPolynomial (N + 1) (coefficientVector (N + 1) (D * X ^ j))
      rw [vectorPolynomial_coefficientVector _ _ hdeg]; exact dvd_mul_right _ _
    have := (Submodule.mem_orthogonal _ w).mp hw _ hmem
    rw [← coefficientVector_vectorPolynomial (N + 1) w, inner_coefficientVector] at this
    exact this
  -- the reversed conjugate `R = ι P`
  set R := (P.reflect N).map (starRingEnd ℂ) with hR
  have hRcoeff : ∀ k ≤ N, R.coeff k = conj (P.coeff (N - k)) := by
    intro k hk; rw [hR, coeff_map, coeff_reflect, revAt_le hk]
  have hconvR : ∀ m, K ≤ m → m ≤ N → ∑ l ∈ range (m + 1), D.coeff l * R.coeff (m - l) = 0 := by
    intro m hKm hmN
    have h0 := horth (N - m) (by omega)
    have hsplit : ∑ k ∈ range (N + 1), P.coeff k * conj ((D * X ^ (N - m)).coeff k) =
        ∑ l ∈ range (m + 1), P.coeff (N - m + l) * conj (D.coeff l) := by
      rw [show N + 1 = (N - m) + (m + 1) by omega, sum_range_add]
      rw [sum_eq_zero (fun k hk ↦ by
        have : ¬ (N - m ≤ k) := by have := mem_range.mp hk; omega
        simp only [coeff_mul_X_pow', this, ↓reduceIte, map_zero, mul_zero]), zero_add]
      apply sum_congr rfl; intro l _
      have : N - m ≤ N - m + l := by omega
      simp only [coeff_mul_X_pow', this, ↓reduceIte, show N - m + l - (N - m) = l by omega]
    rw [hsplit] at h0
    have := congrArg conj h0
    rw [map_sum, map_zero] at this
    rw [← this]
    apply sum_congr rfl; intro l hl
    have hl' := mem_range.mp hl
    rw [hRcoeff (m - l) (by omega), map_mul, Complex.conj_conj, mul_comm,
      show N - (m - l) = N - m + l by omega]
  -- the model-space function `f = ρ/𝒟₁`
  set ρ : ℂ[X] := ∑ m ∈ range K, C ((R * D).coeff m) * X ^ m with hρ
  have hρcoeff : ∀ m, ρ.coeff m = if m < K then (R * D).coeff m else 0 := by
    intro m; rw [hρ, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
    rw [sum_ite_eq]; simp [mem_range]
  have hρdeg : ρ.degree < K := by
    rw [hρ]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe K)).mpr fun m hm ↦ ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (mem_range.mp hm))
  have hRD : ∀ m, (R * D).coeff m = ∑ l ∈ range (m + 1), D.coeff l * R.coeff (m - l) := by
    intro m; rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hD0 : D.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact eval_modelDen_ne haq (r := 0) (by linarith) (by simp)
  have hfR : ∀ m ≤ N, rationalCoeff ρ D m = R.coeff m := by
    apply eq_of_convolution_eq_le D hD0 _ _ N
    intro m hm
    rw [rationalCoeff_convolution ρ D hD0 m, hρcoeff]
    split_ifs with hmK
    · exact hRD m
    · rw [hconvR m (by omega) hm]
  obtain ⟨-, hsum, -, htail⟩ := model_space_tail hq hq1 a haq ρ hρdeg
  set f := fun j ↦ rationalCoeff ρ D j with hf
  have hnn : ∀ j, 0 ≤ ‖f j‖ ^ 2 := fun j ↦ sq_nonneg _
  -- `|g(0)| = |f_N|`
  have hw0 : ‖w 0‖ ^ 2 = ‖f N‖ ^ 2 := by
    have h1 : w 0 = P.coeff 0 := (vectorPolynomial_coeff (N + 1) w 0).symm
    rw [h1]
    change ‖P.coeff 0‖ ^ 2 = ‖rationalCoeff ρ D N‖ ^ 2
    rw [hfR N le_rfl, hRcoeff N le_rfl, Nat.sub_self, Complex.norm_conj]
  have hfN : ‖f N‖ ^ 2 ≤ 16 ^ K * q ^ N * ∑' j, ‖f j‖ ^ 2 := by
    have h1 : ‖f N‖ ^ 2 ≤ ∑' j, ‖f (j + N)‖ ^ 2 := by
      have hs := (summable_nat_add_iff N).mpr hsum
      have := hs.le_tsum 0 (fun j _ ↦ hnn _)
      simpa using this
    exact h1.trans (htail N)
  -- `‖f‖² ≤ (4/3) ‖g‖²`
  have hwnorm : ‖w‖ ^ 2 = ∑ j ∈ range (N + 1), ‖f j‖ ^ 2 := by
    rw [norm_sq_vectorPolynomial, ← hP, ← sum_range_reflect]
    apply sum_congr rfl; intro j hj
    have hj' := mem_range.mp hj
    change ‖P.coeff (N + 1 - 1 - j)‖ ^ 2 = ‖rationalCoeff ρ D j‖ ^ 2
    rw [hfR j (by omega), hRcoeff j (by omega), Complex.norm_conj,
      show N + 1 - 1 - j = N - j by omega]
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  have htail1 := htail (N + 1)
  have hq0 : 0 < q := by linarith
  have hfull : ∑' j, ‖f j‖ ^ 2 ≤ 4 / 3 * ‖w‖ ^ 2 := by
    have h1 : ∑' j, ‖f j‖ ^ 2 ≤ ‖w‖ ^ 2 + 16 ^ K * q ^ (N + 1) * ∑' j, ‖f j‖ ^ 2 :=
      calc ∑' j, ‖f j‖ ^ 2 = ∑ j ∈ range (N + 1), ‖f j‖ ^ 2 + ∑' j, ‖f (j + (N + 1))‖ ^ 2 :=
            hsplit.symm
        _ ≤ ‖w‖ ^ 2 + 16 ^ K * q ^ (N + 1) * ∑' j, ‖f j‖ ^ 2 := by
            rw [hwnorm]; exact add_le_add le_rfl htail1
    have h2 : 16 ^ K * q ^ (N + 1) ≤ 1 / 4 := by
      rw [pow_succ]; nlinarith [pow_pos hq0 N, pow_pos (by norm_num : (0 : ℝ) < 16) K]
    have h3 : 0 ≤ ∑' j, ‖f j‖ ^ 2 := tsum_nonneg hnn
    nlinarith
  rw [hw0]
  calc ‖f N‖ ^ 2 ≤ 16 ^ K * q ^ N * ∑' j, ‖f j‖ ^ 2 := hfN
    _ ≤ 16 ^ K * q ^ N * (4 / 3 * ‖w‖ ^ 2) := by gcongr
    _ = _ := by ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.orth_coeff_zero_le__sol := @SymBoolFunc.orth_coeff_zero_le__sol

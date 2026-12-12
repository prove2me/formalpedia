-- Prove2me | solution 1 for SymBoolFunc.shiftSeries_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:58.598382+00:00
-- url     : https://prove2.me/submissions/082864a8-262e-4b8b-8333-ffd02e3841e5

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem sequenceShift_pow_apply (n : ℕ) (y : ℤ → K) (k : ℤ) :
    (sequenceShift ^ n) y k = y (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceShift ^ n) y (k + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial at the shift gives the coefficient sum used in recurrences. -/
theorem aeval_sequenceShift_apply (P : K[X]) (y : ℤ → K) (k : ℤ) :
    (aeval sequenceShift P) y k = P.sum (fun j a ↦ y (k + j) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    ← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, sequenceShift_pow_apply, mul_comm]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem aeval_sequenceShift_eq_range (P : ℂ[X]) {K : ℕ} (hP : P.natDegree ≤ K) (y : ℤ → ℂ)
    (k : ℤ) : aeval sequenceShift P y k = ∑ i ∈ range (K + 1), P.coeff i * y (k + i) := by
  rw [aeval_sequenceShift_apply, sum_over_range' P (fun _ ↦ mul_zero _) (K + 1) (by omega)]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

/-- If `∑_{i+j=m} θ_i κ_j = δ_m`, then `Θ(S) w = ṽ`. -/
theorem shiftSeries_inverse__sol {κ : ℕ → ℂ} {y : ℤ → ℂ}
    (hs : ∀ k : ℤ, Summable fun j : ℕ ↦ κ j * y (k + j)) (Θ : ℂ[X])
    (hconv : ∀ m, ∑ i ∈ range (m + 1), Θ.coeff i * κ (m - i) = (1 : ℂ[X]).coeff m) :
    aeval sequenceShift Θ (fun k ↦ ∑' j : ℕ, κ j * y (k + j)) = y := by
  funext k
  set d := Θ.natDegree
  rw [aeval_sequenceShift_eq_range Θ le_rfl]
  set F : ℕ → ℕ → ℂ := fun i m ↦ (if i ≤ m then Θ.coeff i * κ (m - i) else 0) * y (k + m)
    with hF
  have hext : ∀ i : ℕ, F i = Function.extend (fun j : ℕ ↦ j + i)
      (fun j : ℕ ↦ Θ.coeff i * (κ j * y (k + i + j))) 0 := by
    intro i; funext m
    have hinj : Function.Injective (fun j : ℕ ↦ j + i) := add_left_injective i
    by_cases hm : i ≤ m
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + i := ⟨m - i, by omega⟩
      rw [hinj.extend_apply, hF]
      simp only [show i ≤ j + i from by omega, ↓reduceIte, show j + i - i = j from by omega]
      push_cast; ring_nf
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨j, rfl⟩; omega), hF]
      simp [hm]
  have hsumF : ∀ i ∈ range (d + 1), Summable (F i) := by
    intro i _
    rw [hext i]
    exact (summable_extend_zero (add_left_injective i)).mpr ((hs (k + i)).mul_left _)
  have hre : ∀ i ∈ range (d + 1), Θ.coeff i * ∑' j : ℕ, κ j * y (k + i + j) = ∑' m, F i m := by
    intro i _
    rw [hext i, tsum_extend_zero (add_left_injective i), tsum_mul_left]
  rw [sum_congr rfl hre, ← Summable.tsum_finsetSum hsumF]
  have hconv' : ∀ m, ∑ i ∈ range (d + 1), F i m = (1 : ℂ[X]).coeff m * y (k + m) := by
    intro m
    rw [hF]; simp only; rw [← sum_mul, ← hconv m]
    congr 1
    have h1 : ∑ i ∈ range (d + 1), (if i ≤ m then Θ.coeff i * κ (m - i) else 0) =
        ∑ i ∈ range (d + m + 1), (if i ≤ m then Θ.coeff i * κ (m - i) else 0) := by
      apply sum_subset (range_subset_range.mpr (by omega))
      intro i hi hni
      rw [mem_range] at hi hni
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    have h2 : ∑ i ∈ range (d + m + 1), (if i ≤ m then Θ.coeff i * κ (m - i) else 0) =
        ∑ i ∈ range (m + 1), (if i ≤ m then Θ.coeff i * κ (m - i) else 0) := by
      symm; apply sum_subset (range_subset_range.mpr (by omega))
      intro i _ hni
      rw [mem_range] at hni
      simp [show ¬ (i ≤ m) from by omega]
    rw [h1, h2]
    apply sum_congr rfl; intro i hi
    simp [show i ≤ m from by have := mem_range.mp hi; omega]
  simp_rw [hconv']
  rw [tsum_eq_single 0 (fun m hm ↦ by simp [coeff_one, hm])]
  simp

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.shiftSeries_inverse__sol := @SymBoolFunc.shiftSeries_inverse__sol

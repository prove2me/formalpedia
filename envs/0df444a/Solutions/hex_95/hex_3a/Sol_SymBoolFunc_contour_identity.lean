-- Prove2me | solution 1 for SymBoolFunc.contour_identity
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:59.225804+00:00
-- url     : https://prove2.me/submissions/e7806105-123b-432b-9f56-3d78eba1c988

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
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Theorems.hex_28.hex_d6.Thm_SymBoolFunc_circleIntegral_tsum_zpow
import Theorems.hex_01.hex_b7.Thm_SymBoolFunc_prediction_left

section

namespace SymBoolFunc

open Polynomial Finset

theorem coeff_testGF (n : ℕ) (f : ℂ[X]) (k : ℕ) :
    (testGF n f).coeff k =
      if k ≤ n then (-1 : ℂ) ^ k * (n.choose k : ℂ) * f.eval ((n : ℂ) - 2 * k) else 0 := by
  rw [testGF, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [mem_range]

end SymBoolFunc

end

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

theorem twoSidedPolynomialRecurrence_iff_aeval {P : K[X]} {y : ℤ → K} :
    TwoSidedPolynomialRecurrence y P ↔ (aeval sequenceShift P) y = 0 := by
  simp only [TwoSidedPolynomialRecurrence, funext_iff, aeval_sequenceShift_apply, Pi.zero_apply]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem shift_eq_zero {w : ℤ → K} (h : sequenceShift w = 0) : w = 0 := by
  funext k
  have := congrFun h (k - 1)
  simpa [sequenceShift] using this

/-- The minimal polynomial of a two-sided sequence does not vanish at zero. -/
theorem IsMinimalPolynomial.coeff_zero_ne_zero {y : ℤ → K} {P : K[X]}
    (hP : IsMinimalPolynomial y P) : P.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨Q, hQ⟩ : X ∣ P := X_dvd_iff.mpr h0
  have hQrec : TwoSidedPolynomialRecurrence y Q := by
    have hy := twoSidedPolynomialRecurrence_iff_aeval.mp hP.2.1
    rw [hQ, map_mul, Module.End.mul_apply, aeval_X] at hy
    exact twoSidedPolynomialRecurrence_iff_aeval.mpr (shift_eq_zero hy)
  have hdvd := hP.2.2 Q hQrec
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hP.1.ne_zero hQ
  have hle := natDegree_le_of_dvd hdvd hQ0
  rw [hQ, natDegree_mul X_ne_zero hQ0, natDegree_X] at hle
  omega

open Finset in
/-- The monic reverse `z^d P(1/z)/P(0)`. -/
noncomputable def monicReverse (P : K[X]) : K[X] := C (P.coeff 0)⁻¹ * P.reverse

theorem natDegree_monicReverse {P : K[X]} (h0 : P.coeff 0 ≠ 0) :
    (monicReverse P).natDegree = P.natDegree := by
  rw [monicReverse, natDegree_C_mul (inv_ne_zero h0), reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (Or.inr h0), Nat.sub_zero]

theorem monic_monicReverse {P : K[X]} (h0 : P.coeff 0 ≠ 0) : (monicReverse P).Monic := by
  rw [Monic, monicReverse, leadingCoeff_mul, leadingCoeff_C, reverse_leadingCoeff,
    trailingCoeff_eq_coeff_zero h0, inv_mul_cancel₀ h0]

theorem coeff_monicReverse {P : K[X]} (j : ℕ) (hj : j ≤ P.natDegree) :
    (monicReverse P).coeff j = (P.coeff 0)⁻¹ * P.coeff (P.natDegree - j) := by
  rw [monicReverse, coeff_C_mul, coeff_reverse, revAt_le hj]

open Finset in
theorem TwoSidedPolynomialRecurrence.reflect {y : ℤ → K} {P : K[X]}
    (hy : TwoSidedPolynomialRecurrence y P) (h0 : P.coeff 0 ≠ 0) (b : ℤ) :
    TwoSidedPolynomialRecurrence (fun k ↦ y (b - k)) (monicReverse P) := by
  set d := P.natDegree
  have hdR : (monicReverse P).degree < (d + 1 : ℕ) := by
    rw [degree_lt_iff_coeff_zero]; intro m hm
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_monicReverse h0]; exact_mod_cast hm
  have hd : P.degree < (d + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self d)
  intro k
  rw [← Polynomial.sum_fin (fun j a ↦ y (b - (k + j)) * a) (fun _ ↦ mul_zero _) hdR,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ y (b - (k + j)) * (monicReverse P).coeff j)]
  have he := hy (b - k - d)
  rw [← Polynomial.sum_fin (fun j a ↦ y (b - k - d + j) * a) (fun _ ↦ mul_zero _) hd,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ y (b - k - d + j) * P.coeff j)] at he
  rw [← sum_range_reflect] at he
  have : ∑ j ∈ range (d + 1), y (b - (k + j)) * (monicReverse P).coeff j =
      (P.coeff 0)⁻¹ *
        ∑ j ∈ range (d + 1), y (b - k - d + ↑(d + 1 - 1 - j)) * P.coeff (d + 1 - 1 - j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [coeff_monicReverse j hjd, show d + 1 - 1 - j = d - j by omega,
      show b - k - (d : ℤ) + ((d - j : ℕ) : ℤ) = b - (k + j) by push_cast [Nat.cast_sub hjd]; ring]
    ring
  rw [this, he, mul_zero]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem coeffL1Norm_eq_sum {d : ℕ} (P : ℂ[X]) (hd : P.degree < d) :
    coeffL1Norm P = ∑ j : Fin d, ‖P.coeff j.val‖ :=
  (Polynomial.sum_fin (fun _ c ↦ ‖c‖) (fun _ ↦ norm_zero) hd).symm

theorem coeffL1Norm_pos {P : ℂ[X]} (hP : P ≠ 0) : 0 < coeffL1Norm P := by
  have hn : P.coeff P.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hP
  apply sum_pos' (fun _ _ ↦ norm_nonneg _)
  exact ⟨P.natDegree, mem_support_iff.mpr hn, norm_pos_iff.mpr hn⟩

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem reverse_X_sub_C' (a : ℂ) : (X - C a).reverse = 1 - C a * X := by
  ext n
  rw [coeff_reverse, natDegree_X_sub_C]
  rcases n with _ | _ | n
  · rw [revAt_le (by norm_num)]; simp
  · rw [revAt_le (by norm_num)]; simp [coeff_one]
  · rw [revAt_eq_self_of_lt (by omega)]
    simp [coeff_X, coeff_one]

theorem reverse_multiset_prod (s : Multiset ℂ[X]) :
    (s.prod).reverse = (s.map reverse).prod := by
  induction s using Multiset.induction with
  | empty => simp [reverse]
  | cons p s ih => rw [Multiset.prod_cons, reverse_mul_of_domain, ih, Multiset.map_cons,
      Multiset.prod_cons]

theorem monicReverse_eq_prod {P : ℂ[X]} (hP : P.Monic) (h0 : P.coeff 0 ≠ 0) :
    monicReverse P = (P.roots.map fun a ↦ X - C a⁻¹).prod := by
  have hsplit := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    IsAlgClosed.card_roots_eq_natDegree
  have hroot0 : ∀ a ∈ P.roots, a ≠ 0 := by
    intro a ha h; apply h0
    rw [coeff_zero_eq_eval_zero]
    have := (mem_roots hP.ne_zero).mp ha
    rw [h] at this; exact this
  have hrev : P.reverse =
      C ((P.roots.map fun a ↦ -a).prod) * (P.roots.map fun a ↦ X - C a⁻¹).prod := by
    conv_lhs => rw [← hsplit]
    rw [reverse_multiset_prod, Multiset.map_map]
    rw [show (P.roots.map (reverse ∘ fun a ↦ X - C a)) =
        P.roots.map (fun a ↦ C (-a) * (X - C a⁻¹)) from Multiset.map_congr rfl fun a ha ↦ by
          simp only [Function.comp, reverse_X_sub_C']
          rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ (hroot0 a ha)]
          simp; ring]
    rw [Multiset.prod_map_mul, map_multiset_prod C, Multiset.map_map]
    rfl
  have hc0 : P.coeff 0 = (P.roots.map fun a ↦ -a).prod := by
    rw [coeff_zero_eq_eval_zero]
    conv_lhs => rw [← hsplit]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro a _; simp
  rw [monicReverse, hrev, ← mul_assoc, ← C_mul, ← hc0, inv_mul_cancel₀ h0, C_1, one_mul]

theorem roots_monicReverse {P : ℂ[X]} (hP : P.Monic) (h0 : P.coeff 0 ≠ 0) :
    (monicReverse P).roots = P.roots.map (·⁻¹) := by
  rw [monicReverse_eq_prod hP h0,
    show (P.roots.map fun a ↦ X - C a⁻¹) = (P.roots.map (·⁻¹)).map fun b ↦ X - C b by
      rw [Multiset.map_map]; rfl]
  exact roots_multiset_prod_X_sub_C _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Metric Finset
open scoped ComplexConjugate

theorem coeffL1Norm_reverse {A : ℂ[X]} (h0 : A.coeff 0 ≠ 0) :
    coeffL1Norm A.reverse = coeffL1Norm A := by
  have hd : A.reverse.natDegree = A.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr h0), Nat.sub_zero]
  have hdA : A.degree < (A.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  have hdR : A.reverse.degree < (A.natDegree + 1 : ℕ) := by
    rw [← hd]; exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  rw [coeffL1Norm_eq_sum _ hdR, coeffL1Norm_eq_sum _ hdA,
    Fin.sum_univ_eq_sum_range (fun j ↦ ‖A.reverse.coeff j‖),
    Fin.sum_univ_eq_sum_range (fun j ↦ ‖A.coeff j‖), ← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hj' : j < A.natDegree + 1 := mem_range.mp hj
  rw [coeff_reverse, revAt_le (by omega)]
  congr 2; omega

/-- The other side of Lemma `lem:recurrence-prediction`: prediction to the right, by reflecting
the sequence and reversing the annihilator. -/
theorem prediction_right {v : ℤ → ℂ} {Pv : ℂ[X]} (hPm : Pv.Monic)
    (hvP : TwoSidedPolynomialRecurrence v Pv) {η : ℝ}
    (hη : 0 ≤ η) (hroots : ∀ a ∈ Pv.roots, ‖a‖ ≤ Real.exp η) (A : ℂ[X]) (hPA : Pv ∣ A)
    (ha : 1 ≤ A.natDegree) (hA0 : A.coeff 0 ≠ 0)
    (hAl : 1 ≤ ‖A.leadingCoeff‖) {h : ℝ} (hh : 1 ≤ h) (hAh : coeffL1Norm A ≤ Real.exp h)
    {V : ℝ} (k₀ : ℤ) (hobs : ∀ i : ℕ, i < A.natDegree → ‖v (k₀ + i)‖ ≤ V) (b : ℕ)
    (hb : 1 ≤ b) :
    ‖v (k₀ + (A.natDegree - 1 : ℕ) + b)‖ ≤ predictionBound V A.natDegree b h η := by
  set c : ℤ := k₀ + (A.natDegree - 1 : ℕ) with hc
  have hP0 : Pv.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨Q, hQ⟩ := hPA
    apply hA0
    rw [hQ, mul_coeff_zero, h0, zero_mul]
  have hvP' := hvP.reflect hP0 c
  have hPm' := monic_monicReverse hP0
  have hPA' : monicReverse Pv ∣ A.reverse := by
    obtain ⟨Q, hQ⟩ := hPA
    rw [hQ, reverse_mul_of_domain, monicReverse]
    exact (C_mul_dvd (inv_ne_zero hP0)).mpr (dvd_mul_right _ _)
  have hroots' : ∀ x ∈ (monicReverse Pv).roots, Real.exp (-η) ≤ ‖x‖ := by
    rw [roots_monicReverse hPm hP0]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0] at hy
      exact hP0 (by rw [coeff_zero_eq_eval_zero]; exact (mem_roots hPm.ne_zero).mp hy)
    rw [norm_inv, Real.exp_neg]
    exact inv_anti₀ (norm_pos_iff.mpr hy0) (hroots y hy)
  have hd : A.reverse.natDegree = A.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hA0), Nat.sub_zero]
  have key := prediction_left hPm' hvP' hη hroots' A.reverse hPA' (by rw [hd]; exact ha)
    (by rw [coeff_zero_reverse]; exact hAl) hh (by rw [coeffL1Norm_reverse hA0]; exact hAh)
    (V := V) 0 (fun i hi ↦ by
      rw [hd] at hi
      have e : c - (0 + (i : ℤ)) = k₀ + ((A.natDegree - 1 - i : ℕ) : ℤ) := by
        rw [hc]; omega
      change ‖v (c - (0 + (i : ℤ)))‖ ≤ V
      rw [e]; exact hobs _ (by omega)) b hb
  rw [hd] at key
  rwa [show c - (0 - (b : ℤ)) = k₀ + ((A.natDegree - 1 : ℕ) : ℤ) + b by rw [hc]; ring] at key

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

theorem predictionBound_le_exp {V h η ε : ℝ} (hV : 0 ≤ V) (hh : 0 ≤ h) (hη : 0 ≤ η)
    (hε : 0 < ε) {d b j : ℕ} (hb : 1 ≤ b) (hbj : b ≤ j) :
    predictionBound V d b h η ≤
      V * d * (2 / ε) * Real.exp (h + 4 * h / ε) * Real.exp ((η + ε) * j) := by
  unfold predictionBound
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hbj' : (b : ℝ) ≤ j := by exact_mod_cast hbj
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsq1 : Real.sqrt (d * b) ≤ d * b := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · simp [hd]
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      rw [Real.sqrt_le_left (by positivity)]
      have hdb : (1 : ℝ) ≤ d * b := by nlinarith
      nlinarith
  have hb2 : (b : ℝ) ≤ (2 / ε) * Real.exp (ε / 2 * b) := by
    have h1 := Real.add_one_le_exp (ε / 2 * b)
    have h2 : (2 / ε) * (ε / 2 * b) = b := by field_simp
    have h3 : 0 ≤ 2 / ε := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h3]
  have hs : 2 * Real.sqrt (2 * h * b) ≤ ε / 2 * b + 4 * h / ε := by
    have hxy : (ε / 2 * b) * (4 * h / ε) = 2 * h * b := by field_simp; ring
    have hsq : Real.sqrt (2 * h * b) ≤ (ε / 2 * b + 4 * h / ε) / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg (ε / 2 * b - 4 * h / ε)]
    linarith
  have hexp : Real.exp (h + η * b + 2 * Real.sqrt (2 * h * b)) ≤
      Real.exp (h + 4 * h / ε) * Real.exp (ε / 2 * b) * Real.exp (η * b) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hjb : Real.exp (ε / 2 * b) * Real.exp (ε / 2 * b) * Real.exp (η * b) ≤
      Real.exp ((η + ε) * j) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc V * Real.sqrt (d * b) * Real.exp (h + η * b + 2 * Real.sqrt (2 * h * b))
      ≤ V * (d * b) * (Real.exp (h + 4 * h / ε) * Real.exp (ε / 2 * b) * Real.exp (η * b)) := by
        gcongr
    _ ≤ V * (d * ((2 / ε) * Real.exp (ε / 2 * b))) *
          (Real.exp (h + 4 * h / ε) * Real.exp (ε / 2 * b) * Real.exp (η * b)) := by
        gcongr
    _ = V * d * (2 / ε) * Real.exp (h + 4 * h / ε) *
          (Real.exp (ε / 2 * b) * Real.exp (ε / 2 * b) * Real.exp (η * b)) := by ring
    _ ≤ _ := by gcongr

theorem IsMinimalPolynomial.eq_zero_of_natDegree_eq_zero {v : ℤ → ℂ} {Pv : ℂ[X]}
    (hv : IsMinimalPolynomial v Pv) (hd : Pv.natDegree = 0) : v = 0 := by
  funext k
  have h := congrFun ((twoSidedPolynomialRecurrence_iff_aeval).mp hv.2.1) k
  rw [aeval_sequenceShift_eq_range Pv hd.le] at h
  simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, add_zero, Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left hv.coeff_zero_ne_zero

/-- Right growth: roots of modulus at most `e^η` give `|v_{k₀+j}| ≤ K e^{(η+ε) j}`. -/
theorem growth_right {v : ℤ → ℂ} {Pv : ℂ[X]} (hv : IsMinimalPolynomial v Pv) {η : ℝ}
    (hη : 0 ≤ η) (hroots : ∀ a ∈ Pv.roots, ‖a‖ ≤ Real.exp η) (k₀ : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ j : ℕ, ‖v (k₀ + j)‖ ≤ K * Real.exp ((η + ε) * j) := by
  set d := Pv.natDegree with hd
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · refine ⟨0, fun j ↦ ?_⟩
    rw [hv.eq_zero_of_natDegree_eq_zero hd0]; simp
  set h := max 1 (Real.log (coeffL1Norm Pv)) with hh
  have hh1 : 1 ≤ h := le_max_left _ _
  have hAh : coeffL1Norm Pv ≤ Real.exp h := by
    have hpos := coeffL1Norm_pos hv.1.ne_zero
    calc coeffL1Norm Pv = Real.exp (Real.log (coeffL1Norm Pv)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp h := Real.exp_le_exp.mpr (le_max_right _ _)
  set V := ∑ i ∈ range d, ‖v (k₀ + i)‖ with hV
  have hV0 : 0 ≤ V := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hobs : ∀ i : ℕ, i < d → ‖v (k₀ + i)‖ ≤ V := fun i hi ↦
    single_le_sum (f := fun i : ℕ ↦ ‖v (k₀ + (i : ℤ))‖) (fun _ _ ↦ norm_nonneg _)
      (mem_range.mpr hi)
  refine ⟨V * d * (2 / ε) * Real.exp (h + 4 * h / ε) + V, fun j ↦ ?_⟩
  have hexp1 : 1 ≤ Real.exp ((η + ε) * j) := Real.one_le_exp (by positivity)
  have hK0 : 0 ≤ V * d * (2 / ε) * Real.exp (h + 4 * h / ε) := by positivity
  have hsplit : V * d * (2 / ε) * Real.exp (h + 4 * h / ε) * Real.exp ((η + ε) * j) ≤
      (V * d * (2 / ε) * Real.exp (h + 4 * h / ε) + V) * Real.exp ((η + ε) * j) := by
    nlinarith [Real.exp_pos ((η + ε) * j)]
  rcases lt_or_ge j d with hj | hj
  · calc ‖v (k₀ + j)‖ ≤ V := hobs j hj
      _ ≤ (V * d * (2 / ε) * Real.exp (h + 4 * h / ε) + V) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp1 (by positivity)
  · have key := prediction_right hv.1 hv.2.1 hη hroots Pv dvd_rfl hd0
      hv.coeff_zero_ne_zero (by rw [hv.1.leadingCoeff, norm_one]) hh1 hAh k₀ hobs
      (j - d + 1) (by omega)
    rw [show k₀ + ((Pv.natDegree - 1 : ℕ) : ℤ) + ((j - d + 1 : ℕ) : ℤ) = k₀ + j by omega] at key
    exact key.trans ((predictionBound_le_exp hV0 (by linarith) hη hε (by omega)
      (by omega)).trans hsplit)

/-- Left growth: roots of modulus at least `e^{-η}` give `|v_{k₀-j}| ≤ K e^{(η+ε) j}`. -/
theorem growth_left {v : ℤ → ℂ} {Pv : ℂ[X]} (hv : IsMinimalPolynomial v Pv) {η : ℝ}
    (hη : 0 ≤ η) (hroots : ∀ a ∈ Pv.roots, Real.exp (-η) ≤ ‖a‖) (k₀ : ℤ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K : ℝ, ∀ j : ℕ, ‖v (k₀ - j)‖ ≤ K * Real.exp ((η + ε) * j) := by
  set d := Pv.natDegree with hd
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · refine ⟨0, fun j ↦ ?_⟩
    rw [hv.eq_zero_of_natDegree_eq_zero hd0]; simp
  have hP0 := hv.coeff_zero_ne_zero
  set c : ℂ := (Pv.coeff 0)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero hP0
  set A : ℂ[X] := C c * Pv with hA
  have hAdeg : A.natDegree = d := natDegree_C_mul hc0
  have hA0 : A.coeff 0 = 1 := by rw [hA, coeff_C_mul, hc, inv_mul_cancel₀ hP0]
  set h := max 1 (Real.log (coeffL1Norm A)) with hh
  have hh1 : 1 ≤ h := le_max_left _ _
  have hAh : coeffL1Norm A ≤ Real.exp h := by
    have hpos := coeffL1Norm_pos (show A ≠ 0 from mul_ne_zero (C_ne_zero.mpr hc0) hv.1.ne_zero)
    calc coeffL1Norm A = Real.exp (Real.log (coeffL1Norm A)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp h := Real.exp_le_exp.mpr (le_max_right _ _)
  set V := ∑ i ∈ range d, ‖v (k₀ + i)‖ with hV
  have hV0 : 0 ≤ V := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hobs : ∀ i : ℕ, i < A.natDegree → ‖v (k₀ + i)‖ ≤ V := fun i hi ↦
    single_le_sum (f := fun i : ℕ ↦ ‖v (k₀ + (i : ℤ))‖) (fun _ _ ↦ norm_nonneg _)
      (mem_range.mpr (hAdeg ▸ hi))
  refine ⟨V * d * (2 / ε) * Real.exp (h + 4 * h / ε) + V, fun j ↦ ?_⟩
  have hexp1 : 1 ≤ Real.exp ((η + ε) * j) := Real.one_le_exp (by positivity)
  have hK0 : 0 ≤ V * d * (2 / ε) * Real.exp (h + 4 * h / ε) := by positivity
  have hsplit : V * d * (2 / ε) * Real.exp (h + 4 * h / ε) * Real.exp ((η + ε) * j) ≤
      (V * d * (2 / ε) * Real.exp (h + 4 * h / ε) + V) * Real.exp ((η + ε) * j) := by
    nlinarith [Real.exp_pos ((η + ε) * j)]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    calc ‖v (k₀ - ((0 : ℕ) : ℤ))‖ = ‖v (k₀ + ((0 : ℕ) : ℤ))‖ := by simp
      _ ≤ V := hobs 0 (by omega)
      _ ≤ (V * d * (2 / ε) * Real.exp (h + 4 * h / ε) + V) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp1 (by positivity)
  · have key := prediction_left hv.1 hv.2.1 hη hroots A (Dvd.intro_left _ rfl)
      (by omega) (by rw [hA0, norm_one]) hh1 hAh k₀ hobs j hj
    rw [hAdeg] at key
    exact key.trans ((predictionBound_le_exp hV0 (by linarith) hη hε hj le_rfl).trans hsplit)

theorem summable_of_le_exp {u : ℕ → ℝ} {K c : ℝ} (hc : c < 0)
    (hu : ∀ j : ℕ, ‖u j‖ ≤ K * Real.exp (c * j)) : Summable u := by
  refine Summable.of_norm_bounded (g := fun j : ℕ ↦ K * Real.exp (c * j)) ?_ hu
  refine Summable.mul_left K ?_
  simpa only [mul_comm c] using Real.summable_exp_nat_mul_iff.mpr hc

theorem tsum_ite_inner (v : ℤ → ℂ) (m k : ℕ) :
    (∑' j : ℕ, if (j : ℤ) + ((m : ℤ) - k - 1) = -1 then v (m + j) else 0) =
      if m ≤ k then v k else 0 := by
  by_cases hmk : m ≤ k
  · rw [tsum_eq_single (k - m) (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ (hj (by omega)).elim),
      ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim, ite_eq_left_iff.mpr fun h ↦ (h hmk).elim]
    congr 1; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ (hmk h).elim]
    exact (tsum_congr fun j ↦ ite_eq_right_iff.mpr fun h ↦ (hmk (by omega)).elim).trans tsum_zero

theorem tsum_ite_outer (v : ℤ → ℂ) (m k : ℕ) :
    (∑' j : ℕ, if -((j : ℤ) + 1) + ((m : ℤ) - k - 1) = -1 then v (m - ((j + 1 : ℕ) : ℤ))
      else 0) = if k < m then v k else 0 := by
  by_cases hmk : k < m
  · rw [tsum_eq_single (m - k - 1) (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ (hj (by omega)).elim),
      ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim, ite_eq_left_iff.mpr fun h ↦ (h hmk).elim]
    congr 1; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ (hmk h).elim]
    exact (tsum_congr fun j ↦ ite_eq_right_iff.mpr fun h ↦ (hmk (by omega)).elim).trans tsum_zero

theorem ne_zero_of_mem_sphere_zero {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ Metric.sphere 0 R) :
    z ≠ 0 := by
  rintro rfl
  rw [mem_sphere_zero_iff_norm, norm_zero] at hz
  exact hR.ne' hz.symm

/-- Lemma `lem:contour-identity`. If every root of the minimal polynomial of `v` has drift at
most `η < τ`, then with `Φ(z) = R_v(z) S̃_f(z)/z`,
`⟨f, v⟩ = (2πi)^{-1} ∮_{|z| = e^{-τ}} Φ - (2πi)^{-1} ∮_{|z| = e^τ} Φ`, where `R_v` is given by
the first series of `eq:retained-generating-function` on the inner circle and by the second on
the outer circle. The contribution of each root `λ` is `[p_λ(ϑ) S_f]_{ν=λ}`, by Lemma
`lem:binomial-transform`(c) (`testPairing_spectral`). -/
theorem contour_identity__sol {v : ℤ → ℂ} {Pv : ℂ[X]} (hv : IsMinimalPolynomial v Pv) {η τ : ℝ}
    (hroots : ∀ a ∈ Pv.roots, rootDrift a ≤ η) (hτ : η < τ) (n : ℕ) (f : ℂ[X]) :
    testPairing n f v =
      (2 * Real.pi * Complex.I)⁻¹ *
        ((∮ z in C(0, Real.exp (-τ)), gfInner v n z * testGFTilde n f z / z) -
          ∮ z in C(0, Real.exp τ), gfOuter v n z * testGFTilde n f z / z) := by
  rcases Nat.eq_zero_or_pos Pv.natDegree with hd0 | hd0
  · have hv0 := hv.eq_zero_of_natDegree_eq_zero hd0
    subst hv0
    simp [testPairing, gfInner, gfOuter, circleIntegral]
  obtain ⟨a, ha⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hd0)
  have ha' : a ∈ Pv.roots := (mem_roots hv.1.ne_zero).mpr ha
  have hη : 0 ≤ η := (abs_nonneg _).trans (hroots a ha')
  have hP0 : Pv.eval 0 ≠ 0 := by rw [← coeff_zero_eq_eval_zero]; exact hv.coeff_zero_ne_zero
  have hroot_ne : ∀ a ∈ Pv.roots, a ≠ 0 := fun a ha h0 ↦ hP0 (by
    have := (mem_roots hv.1.ne_zero).mp ha; rw [h0] at this; exact this)
  have hup : ∀ a ∈ Pv.roots, ‖a‖ ≤ Real.exp η := fun a ha ↦ by
    have h1 := (abs_le.mp (hroots a ha)).2
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr (hroot_ne a ha)
    calc ‖a‖ = Real.exp (Real.log ‖a‖) := (Real.exp_log hpos).symm
      _ ≤ Real.exp η := Real.exp_le_exp.mpr h1
  have hlow : ∀ a ∈ Pv.roots, Real.exp (-η) ≤ ‖a‖ := fun a ha ↦ by
    have h1 := (abs_le.mp (hroots a ha)).1
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr (hroot_ne a ha)
    calc Real.exp (-η) ≤ Real.exp (Real.log ‖a‖) := Real.exp_le_exp.mpr h1
      _ = ‖a‖ := Real.exp_log hpos
  set ε := (τ - η) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set m : ℕ := n / 2 with hm
  set γ : ℕ → ℂ := fun k ↦ (testGF n f).coeff k with hγ
  obtain ⟨K₁, hK₁⟩ := growth_right hv hη hup (m : ℤ) hε0
  obtain ⟨K₂, hK₂⟩ := growth_left hv hη hlow ((m : ℤ) - 1) hε0
  have hR₁ : 0 < Real.exp (-τ) := Real.exp_pos _
  have hR₂ : 0 < Real.exp τ := Real.exp_pos _
  -- the inner circle
  have hsum₁ : ∀ k : ℕ, Summable fun j : ℕ ↦
      ‖v (m + j)‖ * Real.exp (-τ) ^ ((j : ℤ) + ((m : ℤ) - k - 1)) := by
    intro k
    refine summable_of_le_exp (K := K₁ * Real.exp (-τ) ^ ((m : ℤ) - k - 1)) (c := -ε)
      (by linarith) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), zpow_add₀ hR₁.ne', zpow_natCast]
    have hRj : Real.exp (-τ) ^ j = Real.exp (-τ * j) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [hRj]
    calc ‖v (m + j)‖ * (Real.exp (-τ * j) * Real.exp (-τ) ^ ((m : ℤ) - k - 1))
        ≤ K₁ * Real.exp ((η + ε) * j) *
            (Real.exp (-τ * j) * Real.exp (-τ) ^ ((m : ℤ) - k - 1)) :=
          mul_le_mul_of_nonneg_right (hK₁ j) (by positivity)
      _ = K₁ * Real.exp (-τ) ^ ((m : ℤ) - k - 1) * Real.exp (-ε * j) := by
          rw [show -ε * (j : ℝ) = (η + ε) * j + -τ * j by rw [hε]; ring, Real.exp_add]; ring
  have hpt₁ : Set.EqOn (fun z ↦ gfInner v n z * testGFTilde n f z / z)
      (fun z ↦ ∑ k ∈ range (n + 1),
        γ k * ∑' j : ℕ, v (m + j) * z ^ ((j : ℤ) + ((m : ℤ) - k - 1)))
      (Metric.sphere 0 (Real.exp (-τ))) := by
    intro z hz
    have hz0 := ne_zero_of_mem_sphere_zero hR₁ hz
    simp only [gfInner, testGFTilde]
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_div_assoc, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [zpow_add₀ hz0, zpow_sub_one₀ hz0, zpow_natCast]
    ring
  have hI₁ : (∮ z in C(0, Real.exp (-τ)), gfInner v n z * testGFTilde n f z / z) =
      2 * Real.pi * Complex.I * ∑ k ∈ range (n + 1), γ k * (if m ≤ k then v k else 0) := by
    have hci : ∀ k ∈ range (n + 1), CircleIntegrable (fun z ↦
        γ k * ∑' j : ℕ, v (m + j) * z ^ ((j : ℤ) + ((m : ℤ) - k - 1))) 0 (Real.exp (-τ)) :=
      fun k _ ↦ (circleIntegral_tsum_zpow hR₁ (hsum₁ k)).1.const_smul (a := γ k)
    rw [circleIntegral.integral_congr hR₁.le hpt₁, circleIntegral.integral_fun_sum hci, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [circleIntegral.integral_const_mul, (circleIntegral_tsum_zpow hR₁ (hsum₁ k)).2,
      tsum_ite_inner]
    ring
  -- the outer circle
  have hsum₂ : ∀ k : ℕ, Summable fun j : ℕ ↦
      ‖v (m - ((j + 1 : ℕ) : ℤ))‖ * Real.exp τ ^ (-((j : ℤ) + 1) + ((m : ℤ) - k - 1)) := by
    intro k
    refine summable_of_le_exp
      (K := K₂ * Real.exp τ ^ ((m : ℤ) - k - 1) * Real.exp (-τ)) (c := -ε)
      (by linarith) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), zpow_add₀ hR₂.ne',
      show (-((j : ℤ) + 1)) = -(((j + 1 : ℕ)) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    have hRj : (Real.exp τ ^ (j + 1))⁻¹ = Real.exp (-τ) * Real.exp (-τ * j) := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]; push_cast; ring_nf
    rw [hRj, show (m : ℤ) - ((j + 1 : ℕ) : ℤ) = (m : ℤ) - 1 - j by push_cast; ring]
    calc ‖v ((m : ℤ) - 1 - j)‖ *
          (Real.exp (-τ) * Real.exp (-τ * j) * Real.exp τ ^ ((m : ℤ) - k - 1))
        ≤ K₂ * Real.exp ((η + ε) * j) *
            (Real.exp (-τ) * Real.exp (-τ * j) * Real.exp τ ^ ((m : ℤ) - k - 1)) :=
          mul_le_mul_of_nonneg_right (hK₂ j) (by positivity)
      _ = K₂ * Real.exp τ ^ ((m : ℤ) - k - 1) * Real.exp (-τ) * Real.exp (-ε * j) := by
          rw [show -ε * (j : ℝ) = (η + ε) * j + -τ * j by rw [hε]; ring, Real.exp_add]; ring
  have hpt₂ : Set.EqOn (fun z ↦ gfOuter v n z * testGFTilde n f z / z)
      (fun z ↦ ∑ k ∈ range (n + 1), -γ k *
        ∑' j : ℕ, v (m - ((j + 1 : ℕ) : ℤ)) * z ^ (-((j : ℤ) + 1) + ((m : ℤ) - k - 1)))
      (Metric.sphere 0 (Real.exp τ)) := by
    intro z hz
    have hz0 := ne_zero_of_mem_sphere_zero hR₂ hz
    simp only [gfOuter, testGFTilde]
    rw [neg_mul, neg_div, mul_sum, sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_div_assoc, ← tsum_mul_right, neg_mul, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun j ↦ ?_
    rw [zpow_add₀ hz0, zpow_sub_one₀ hz0,
      show (-((j : ℤ) + 1)) = -(((j + 1 : ℕ)) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_pow]
    ring
  have hI₂ : (∮ z in C(0, Real.exp τ), gfOuter v n z * testGFTilde n f z / z) =
      2 * Real.pi * Complex.I * ∑ k ∈ range (n + 1), -γ k * (if k < m then v k else 0) := by
    have hci : ∀ k ∈ range (n + 1), CircleIntegrable (fun z ↦ -γ k *
        ∑' j : ℕ, v (m - ((j + 1 : ℕ) : ℤ)) * z ^ (-((j : ℤ) + 1) + ((m : ℤ) - k - 1))) 0
        (Real.exp τ) :=
      fun k _ ↦ (circleIntegral_tsum_zpow hR₂ (hsum₂ k)).1.const_smul (a := -γ k)
    rw [circleIntegral.integral_congr hR₂.le hpt₂, circleIntegral.integral_fun_sum hci, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [circleIntegral.integral_const_mul, (circleIntegral_tsum_zpow hR₂ (hsum₂ k)).2,
      tsum_ite_outer]
    ring
  rw [hI₁, hI₂, ← mul_sub, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul,
    ← sum_sub_distrib, testPairing]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [hγ, coeff_testGF, hkn, ↓reduceIte]
  by_cases hmk : m ≤ k
  · simp only [hmk, ↓reduceIte, show ¬ k < m by omega]; ring
  · simp only [hmk, ↓reduceIte, show k < m by omega]; ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.contour_identity__sol := @SymBoolFunc.contour_identity__sol

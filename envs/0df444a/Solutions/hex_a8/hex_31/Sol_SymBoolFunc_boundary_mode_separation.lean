-- Prove2me | solution 1 for SymBoolFunc.boundary_mode_separation
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T21:00:42.147522+00:00
-- url     : https://prove2.me/submissions/3f72ed90-0338-45d7-b428-8bbecb5bce97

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
import Theorems.hex_df.hex_2f.Thm_SymBoolFunc_divisible_completion
import Theorems.hex_b1.hex_40.Thm_SymBoolFunc_envelope_bound
import Theorems.hex_ae.hex_6a.Thm_SymBoolFunc_omega_decay
import Theorems.hex_46.hex_97.Thm_SymBoolFunc_predEnvelope_growth
import Theorems.hex_5c.hex_f0.Thm_SymBoolFunc_shiftSeries_inverse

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

theorem TwoSidedPolynomialRecurrence.mul_left {P : K[X]} {y : ℤ → K}
    (hy : TwoSidedPolynomialRecurrence y P) (Q : K[X]) :
    TwoSidedPolynomialRecurrence y (Q * P) := by
  rw [twoSidedPolynomialRecurrence_iff_aeval] at hy ⊢
  rw [map_mul, Module.End.mul_apply, hy, map_zero]

theorem TwoSidedPolynomialRecurrence.of_dvd {P Q : K[X]} {y : ℤ → K}
    (hy : TwoSidedPolynomialRecurrence y P) (hPQ : P ∣ Q) :
    TwoSidedPolynomialRecurrence y Q := by
  obtain ⟨A, rfl⟩ := hPQ
  simpa only [mul_comm P A] using hy.mul_left A

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- A monic complex polynomial is the product of `(X - a)^{m_a}` over its distinct roots. -/
theorem monic_eq_prod_roots_pow {P : ℂ[X]} (hP : P.Monic) :
    P = ∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a := by
  classical
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    IsAlgClosed.card_roots_eq_natDegree]
  rw [Finset.prod_multiset_map_count]
  apply Finset.prod_congr rfl
  intro a _
  rw [count_roots]

end SymBoolFunc

end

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

open Polynomial Metric Finset
open scoped ComplexConjugate

theorem eval_div_eval_zero_eq_prod {A : ℂ[X]} (hA0 : A.eval 0 ≠ 0) (z : ℂ) :
    A.eval z / A.eval 0 = (A.roots.map fun α ↦ 1 - α⁻¹ * z).prod := by
  have hA : A ≠ 0 := by rintro rfl; simp at hA0
  have hsplit := (IsAlgClosed.splits A).eq_prod_roots
  have hroot0 : ∀ α ∈ A.roots, α ≠ 0 := by
    intro α hα h; rw [h] at hα; exact hA0 ((mem_roots hA).mp hα)
  have e : ∀ w, A.eval w = A.leadingCoeff * (A.roots.map fun α ↦ w - α).prod := by
    intro w
    conv_lhs => rw [hsplit]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]; congr 2
    apply Multiset.map_congr rfl; intro α _; simp
  have e1 := e z
  have e0 : A.eval 0 = A.leadingCoeff * (A.roots.map fun α ↦ -α).prod := by
    rw [e 0]; congr 2; apply Multiset.map_congr rfl; intro α _; ring
  have hlc : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA
  rw [e1, e0, mul_div_mul_left _ _ hlc, ← Multiset.prod_map_div]
  congr 1; apply Multiset.map_congr rfl; intro α hα
  field_simp [hroot0 α hα]; ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem isCoprime_X_sub_C_pow_of_eval_ne {a : ℂ} {Q : ℂ[X]} (h : Q.eval a ≠ 0) (m : ℕ) :
    IsCoprime ((X - C a) ^ m) Q :=
  IsCoprime.pow_left ((Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C a)).mpr
    (fun hd ↦ h (dvd_iff_isRoot.mp hd)))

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

/-- A recurrence of `ṽ` passes to `w = ∑_j κ_j S^j ṽ`. -/
theorem shiftSeries_recurrence {κ : ℕ → ℂ} {y : ℤ → ℂ}
    (hs : ∀ k : ℤ, Summable fun j : ℕ ↦ κ j * y (k + j)) {P : ℂ[X]}
    (hP : TwoSidedPolynomialRecurrence y P) :
    TwoSidedPolynomialRecurrence (fun k ↦ ∑' j : ℕ, κ j * y (k + j)) P := by
  rw [twoSidedPolynomialRecurrence_iff_aeval] at hP ⊢
  funext k
  rw [aeval_sequenceShift_eq_range P le_rfl, Pi.zero_apply]
  have e : ∑ i ∈ range (P.natDegree + 1), P.coeff i * ∑' j : ℕ, κ j * y (k + (i : ℤ) + j) =
      ∑' j : ℕ, κ j * ∑ i ∈ range (P.natDegree + 1), P.coeff i * y (k + j + (i : ℤ)) := by
    have hsum : ∀ i ∈ range (P.natDegree + 1), Summable fun j : ℕ ↦
        P.coeff i * (κ j * y (k + (i : ℤ) + j)) := fun i _ ↦ (hs (k + (i : ℤ))).mul_left _
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum hsum]
    apply tsum_congr; intro j
    rw [mul_sum]
    apply sum_congr rfl; intro i _
    rw [show k + (i : ℤ) + j = k + j + i by ring]; ring
  rw [e]
  have : ∀ j : ℕ, ∑ i ∈ range (P.natDegree + 1), P.coeff i * y (k + j + i) = 0 := by
    intro j
    have := congrFun hP (k + j)
    rw [aeval_sequenceShift_eq_range P le_rfl] at this
    exact this
  simp [this]

theorem exists_modelDen_eq (D : ℂ[X]) (hD0 : D.coeff 0 = 1) :
    ∃ (K : ℕ) (a : Fin K → ℂ), K = D.natDegree ∧ D = modelDen a ∧ (∀ j, a j ≠ 0) ∧
      ∀ j, ∃ β ∈ D.roots, a j = conj β⁻¹ := by
  classical
  have hD : D ≠ 0 := by rintro rfl; simp at hD0
  have hDe0 : D.eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero, hD0]
  have hroot0 : ∀ β ∈ D.roots, β ≠ 0 := by
    intro β hβ h; rw [h] at hβ
    have := (mem_roots hD).mp hβ; rw [IsRoot, hDe0] at this; exact one_ne_zero this
  set L := D.roots.toList with hL
  refine ⟨L.length, fun j ↦ conj (L.get j)⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [hL, Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]
  · have hprod : D = (D.roots.map fun β ↦ 1 - C β⁻¹ * X).prod := by
      apply Polynomial.funext; intro z
      have := eval_div_eval_zero_eq_prod (A := D) (by rw [hDe0]; exact one_ne_zero) z
      rw [hDe0, div_one] at this
      rw [this, eval_multiset_prod, Multiset.map_map]
      congr 1; apply Multiset.map_congr rfl; intro β _; simp
    rw [hprod, modelDen, ← Fin.prod_ofFn]
    simp only [Complex.conj_conj]
    rw [← Multiset.coe_toList D.roots, Multiset.map_coe, Multiset.prod_coe, ← hL]
    congr 1
    rw [List.map_ofFn.symm.trans (congrArg _ (List.ofFn_get L)) |>.symm.trans ?_]
    rfl
  · intro j
    have : L.get j ∈ D.roots := by rw [← Multiset.mem_toList, ← hL]; exact List.get_mem L j
    exact (_root_.map_ne_zero _).mpr (inv_ne_zero (hroot0 _ this))
  · intro j
    exact ⟨L.get j, by rw [← Multiset.mem_toList, ← hL]; exact List.get_mem L j, rfl⟩

/-- `Θ` has no zeros where `|z| ≤ q^{-1/4}` when `∑_{j ≥ 1} |θ_j| q^{-j/4} < 1 = θ_0`. -/
theorem eval_ne_zero_of_small_tail (Θ : ℂ[X]) (hΘ0 : Θ.coeff 0 = 1) {N : ℕ}
    (hΘN : Θ.natDegree ≤ N) {W : ℝ}
    (htail : ∑ j ∈ Icc 1 N, ‖Θ.coeff j‖ * W ^ j < 1) {z : ℂ} (hz : ‖z‖ ≤ W) :
    Θ.eval z ≠ 0 := by
  intro h0
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hΘN), sum_range_succ', hΘ0, pow_zero, mul_one]
    at h0
  have h1 : ‖(1 : ℂ)‖ ≤ ∑ i ∈ range N, ‖Θ.coeff (i + 1)‖ * W ^ (i + 1) := by
    have : (1 : ℂ) = -∑ i ∈ range N, Θ.coeff (i + 1) * z ^ (i + 1) := by
      linear_combination h0
    rw [this, norm_neg]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)
  have h2 : ∑ i ∈ range N, ‖Θ.coeff (i + 1)‖ * W ^ (i + 1) =
      ∑ j ∈ Icc 1 N, ‖Θ.coeff j‖ * W ^ j := by
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    apply sum_congr rfl; intro i _; rw [add_comm]
  rw [norm_one, h2] at h1
  linarith

theorem isCoprime_of_roots_small {P Θ : ℂ[X]} (hP : P.Monic)
    (h : ∀ a ∈ P.roots, Θ.eval a ≠ 0) : IsCoprime P Θ := by
  classical
  rw [monic_eq_prod_roots_pow hP]
  exact IsCoprime.prod_left fun a ha ↦
    isCoprime_X_sub_C_pow_of_eval_ne (h a (Multiset.mem_toFinset.mp ha)) _

theorem eq_of_coprime_recurrence {P Θ : ℂ[X]} (hc : IsCoprime P Θ) {u : ℤ → ℂ}
    (hP : aeval sequenceShift P u = 0) (hΘ : aeval sequenceShift Θ u = 0) : u = 0 := by
  obtain ⟨s, t, hst⟩ := hc
  have : aeval sequenceShift (s * P + t * Θ) u = u := by rw [hst, map_one]; rfl
  rw [← this, map_add, LinearMap.add_apply, map_mul, map_mul, Module.End.mul_apply,
    Module.End.mul_apply, hP, hΘ, map_zero, map_zero, add_zero]

theorem separationN_props {K B : ℕ} {H σ : ℝ} (hH : 1 ≤ H) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hNB : separationN K B H σ ≤ B) :
    K ≤ separationN K B H σ ∧ 8 ≤ σ * (separationN K B H σ + 2) ∧
      Real.sqrt (2 * separationN K B H σ) * 4 ^ K *
        Real.exp (-σ) ^ ((separationN K B H σ : ℝ) / 4) ≤ 1 / (12 * H) := by
  set N := separationN K B H σ with hN
  set T := 4 * K * Real.log 4 + 2 * Real.log (2 * B) + 4 * Real.log (12 * H) + 12 with hT
  have hTN : T ≤ σ * N := by
    have := Nat.le_ceil (T / σ)
    rw [div_le_iff₀ hσ] at this
    rw [mul_comm]; exact this
  have hlog4 : 1 < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9; push_cast; linarith
  have hlog2B : 0 ≤ Real.log (2 * B) := by
    rcases Nat.eq_zero_or_pos B with hB0 | hB0
    · rw [hB0, Nat.cast_zero, mul_zero, Real.log_zero]
    · apply Real.log_nonneg
      have : (1 : ℝ) ≤ B := by exact_mod_cast hB0
      linarith
  have hlog12 : 0 ≤ Real.log (12 * H) := Real.log_nonneg (by linarith)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hσN : 4 * K + 12 ≤ σ * N := by nlinarith
  have hNR : σ * N ≤ N := by
    have := Nat.cast_nonneg (α := ℝ) N
    nlinarith
  refine ⟨?_, by nlinarith, ?_⟩
  · have : (K : ℝ) ≤ N := by linarith
    exact_mod_cast this
  · have hN1 : (1 : ℝ) ≤ N := by linarith
    have hNB' : (N : ℝ) ≤ B := by exact_mod_cast hNB
    have h2N : 0 < 2 * (N : ℝ) := by linarith
    have hsq : Real.sqrt (2 * N) = Real.exp (Real.log (2 * N) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2N]; ring_nf
    have h4 : (4 : ℝ) ^ K = Real.exp (K * Real.log 4) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    have hq : Real.exp (-σ) ^ ((N : ℝ) / 4) = Real.exp (-(σ * N / 4)) := by
      rw [← Real.exp_mul]; ring_nf
    have h12 : 1 / (12 * H) = Real.exp (-Real.log (12 * H)) := by
      rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
    rw [hsq, h4, hq, h12, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlogN : Real.log (2 * N) ≤ Real.log (2 * B) := Real.log_le_log h2N (by linarith)
    linarith

theorem predEnvelope_mono {V a h η : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) (hh : 0 ≤ h) (hη : 0 ≤ η)
    {b b' : ℕ} (hbb : b ≤ b') : predEnvelope V a h η b ≤ predEnvelope V a h η b' := by
  have hb : (b : ℝ) ≤ b' := by exact_mod_cast hbb
  unfold predEnvelope
  gcongr

/-- The series identity `v_k = ∑_j κ_j ṽ_{k+j}` for `ṽ = Θ(S) v`. -/
theorem series_identity {Θ Pv : ℂ[X]} {v : ℤ → ℂ} (hv : TwoSidedPolynomialRecurrence v Pv)
    (hΘ0 : Θ.coeff 0 = 1) (hcop : IsCoprime Pv Θ)
    (hsum : ∀ k : ℤ, Summable fun j : ℕ ↦ rationalCoeff 1 Θ j * aeval sequenceShift Θ v (k + j)) :
    v = fun k ↦ ∑' j : ℕ, rationalCoeff 1 Θ j * aeval sequenceShift Θ v (k + j) := by
  set vt := aeval sequenceShift Θ v with hvt
  have hvtP : TwoSidedPolynomialRecurrence vt Pv := by
    rw [twoSidedPolynomialRecurrence_iff_aeval, hvt, ← Module.End.mul_apply, ← map_mul,
      mul_comm, map_mul, Module.End.mul_apply, twoSidedPolynomialRecurrence_iff_aeval.mp hv,
      map_zero]
  set w : ℤ → ℂ := fun k ↦ ∑' j : ℕ, rationalCoeff 1 Θ j * vt (k + j) with hw
  have hwP : aeval sequenceShift Pv w = 0 :=
    twoSidedPolynomialRecurrence_iff_aeval.mp (shiftSeries_recurrence hsum hvtP)
  have hwΘ : aeval sequenceShift Θ w = vt := shiftSeries_inverse hsum Θ
    (fun m ↦ rationalCoeff_convolution 1 Θ (by rw [hΘ0]; exact one_ne_zero) m)
  have := eq_of_coprime_recurrence hcop (u := w - v)
    (by rw [map_sub, hwP, twoSidedPolynomialRecurrence_iff_aeval.mp hv, sub_zero])
    (by rw [map_sub, hwΘ, hvt, sub_self])
  exact (sub_eq_zero.mp this).symm

/-- The final arithmetic of Proposition `prop:boundary-mode-separation`. -/
theorem separation_arith {H h ε η' σ : ℝ} {a₀ N : ℕ} (hH : 1 ≤ H) (hh : 1 ≤ h) (hσ : 0 < σ)
    (hε12 : ε ≤ 1 / (12 * H)) (hη'σ : η' ≤ σ / 32) :
    (1 + ε) * H * Real.sqrt (a₀ * (((N + 1 : ℕ) : ℝ) + 1)) *
        Real.exp (h + η' * ((N + 1 : ℕ) : ℝ) + σ * ((N + 1 : ℕ) : ℝ) / 16 + 32 * h / σ) *
          (8 / 7) ≤ separationV H h a₀ N σ := by
  rw [separationV]
  push_cast
  have hε13 : 1 + ε ≤ 13 / 12 := by
    have : 1 / (12 * H) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hN0 := Nat.cast_nonneg (α := ℝ) N
  have hexp : Real.exp (h + η' * (N + 1) + σ * (N + 1) / 16 + 32 * h / σ) ≤
      Real.exp h * Real.exp (σ * (N + 1) / 8 + 64 * h / σ) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : η' * (N + 1) ≤ σ / 32 * (N + 1) := mul_le_mul_of_nonneg_right hη'σ (by linarith)
    have h2 : 32 * h / σ ≤ 64 * h / σ := div_le_div_of_nonneg_right (by linarith) hσ.le
    nlinarith
  rw [show (N : ℝ) + 1 + 1 = N + 2 by ring]
  calc (1 + ε) * H * Real.sqrt (a₀ * (N + 2)) *
        Real.exp (h + η' * (N + 1) + σ * (N + 1) / 16 + 32 * h / σ) * (8 / 7) ≤
      (13 / 12) * H * Real.sqrt (a₀ * (N + 2)) *
        (Real.exp h * Real.exp (σ * (N + 1) / 8 + 64 * h / σ)) * (8 / 7) := by
        gcongr
    _ ≤ _ := by
        have : 0 ≤ H * Real.sqrt (a₀ * (N + 2)) *
            (Real.exp h * Real.exp (σ * (N + 1) / 8 + 64 * h / σ)) := by positivity
        nlinarith

/-- Proposition `prop:boundary-mode-separation`. Let `Y = v + ω` on `1, …, B` with `|Y| ≤ H`,
where the minimal polynomial of `v` has roots of modulus in `[e^{-η}, e^η]`, `v` satisfies an
integer polynomial `Â` of degree `a ≥ 1` with `Â(0) ≠ 0`, and `𝒟(S) ω = 0` for a polynomial `𝒟`
of degree `K` with `𝒟(0) = 1` and roots of modulus at least `e^σ`, `0 < σ ≤ 1`.
Under `eq:separation-conditions`, `|v_k| ≤ V` for `0 ≤ k ≤ B` and
`|ω_k| ≤ 2V √(2B) 4^K e^{-σ(B-k)/2}` for `k ≤ B`. (The manuscript also assumes `B ≥ 1`, `K ≥ 1`
and distinct roots of `𝒟`; none is needed.) -/
theorem boundary_mode_separation__sol {B : ℕ} (v ω : ℤ → ℂ) {H : ℝ} (hH : 1 ≤ H)
    (hY : ∀ k : ℕ, 1 ≤ k → k ≤ B → ‖v k + ω k‖ ≤ H) {Pv : ℂ[X]}
    (hPv : IsMinimalPolynomial v Pv) {η σ : ℝ}
    (hroots : ∀ a ∈ Pv.roots, Real.exp (-η) ≤ ‖a‖ ∧ ‖a‖ ≤ Real.exp η)
    (D : ℂ[X]) (hD0 : D.coeff 0 = 1)
    (hDroots : ∀ a ∈ D.roots, Real.exp σ ≤ ‖a‖) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hω : TwoSidedPolynomialRecurrence ω D)
    (Ahat : ℤ[X]) (hA : TwoSidedPolynomialRecurrence v (Ahat.map (Int.castRingHom ℂ)))
    (ha : 1 ≤ Ahat.natDegree) (hA0 : Ahat.coeff 0 ≠ 0)
    (h₁ : η ≤ σ / 32) (h₂ : separationN D.natDegree B H σ + Ahat.natDegree ≤ B)
    (h₃ : 16 ^ D.natDegree * Real.exp (-σ * B) ≤ 1 / 2) :
    (∀ k : ℕ, k ≤ B →
      ‖v k‖ ≤ separationV H (intHeight Ahat) Ahat.natDegree
        (separationN D.natDegree B H σ) σ) ∧
    (∀ k : ℤ, k ≤ B →
      ‖ω k‖ ≤ 2 * separationV H (intHeight Ahat) Ahat.natDegree
        (separationN D.natDegree B H σ) σ * Real.sqrt (2 * B) * 4 ^ D.natDegree *
          Real.exp (-σ * (B - k) / 2)) := by
  -- the model-space form of `𝒟`
  obtain ⟨K', a, hK', hDa, ha0, haβ⟩ := exists_modelDen_eq D hD0
  set K := D.natDegree with hKdef
  subst hK'
  set q := Real.exp (-σ) with hqdef
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith) |>.trans_le' le_rfl
  have hq4 : 1 / 4 ≤ q := by
    have h1 : Real.exp (-1) ≤ q := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
    have h3 : 1 / 4 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) h2.le
    linarith
  have haq : ∀ j, ‖a j‖ ≤ q := by
    intro j
    obtain ⟨β, hβ, hβa⟩ := haβ j
    have hβn := hDroots β hβ
    have hβ0 : 0 < ‖β‖ := lt_of_lt_of_le (Real.exp_pos _) hβn
    rw [hβa, Complex.norm_conj, norm_inv, hqdef, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hβn
  -- the completion degree
  set a₀ := Ahat.natDegree with ha₀
  set N := separationN K B H σ with hN
  have hNB : N ≤ B := by omega
  obtain ⟨hKN, h8, hεN⟩ := separationN_props (K := K) hH hσ hσ1 hNB
  set ε := Real.sqrt (2 * N) * 4 ^ K * q ^ ((N : ℝ) / 4) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε12 : ε ≤ 1 / (12 * H) := hεN
  have hε8 : ε ≤ 1 / 8 := hε12.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  obtain ⟨Θ, hDΘ, hΘN, hΘ0, hl1, hκs, hκ⟩ :=
    divisible_completion hq4 hq1 a haq ha0 hKN hε8
  rw [← hDa] at hDΘ
  -- `Θ(S)` kills the outward modes
  have hΘω : aeval sequenceShift Θ ω = 0 :=
    twoSidedPolynomialRecurrence_iff_aeval.mp (hω.of_dvd hDΘ)
  set vt := aeval sequenceShift Θ v with hvt
  set U := B - N with hU
  have haU : a₀ ≤ U := by omega
  -- `∑_j |θ_j| ≤ 1 + ε`
  have hθsum : ∑ j ∈ range (N + 1), ‖Θ.coeff j‖ ≤ 1 + ε := by
    rw [sum_range_succ', hΘ0, norm_one, add_comm]
    have e : ∑ i ∈ range N, ‖Θ.coeff (i + 1)‖ = ∑ j ∈ Icc 1 N, ‖Θ.coeff j‖ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
      apply sum_congr rfl; intro i _; rw [add_comm]
    rw [e]
    have : ∑ j ∈ Icc 1 N, ‖Θ.coeff j‖ ≤ ∑ j ∈ Icc 1 N, ‖Θ.coeff j‖ * q ^ (-(j : ℝ) / 4) :=
      sum_le_sum fun j _ ↦ le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq0 hq1.le (by
          have := Nat.cast_nonneg (α := ℝ) j; linarith))
    linarith
  -- the block bound for `ṽ`
  set Vt := (1 + ε) * H with hVt
  have hVt0 : 0 ≤ Vt := by positivity
  have hblock : ∀ k : ℤ, 1 ≤ k → k ≤ U → ‖vt k‖ ≤ Vt := by
    intro k hk1 hkU
    have e : vt k = aeval sequenceShift Θ (v + ω) k := by
      rw [map_add, Pi.add_apply, hΘω, Pi.zero_apply, add_zero]
    rw [e, aeval_sequenceShift_eq_range Θ hΘN]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ range (N + 1), ‖Θ.coeff j * (v + ω) (k + j)‖ ≤
          ∑ j ∈ range (N + 1), ‖Θ.coeff j‖ * H := by
          apply sum_le_sum; intro j hj
          have hj' := mem_range.mp hj
          rw [norm_mul, Pi.add_apply]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have := hY (k + j).toNat (by omega) (by omega)
          rwa [show (((k + j).toNat : ℕ) : ℤ) = k + j by omega] at this
      _ = (∑ j ∈ range (N + 1), ‖Θ.coeff j‖) * H := by rw [sum_mul]
      _ ≤ Vt := by rw [hVt]; exact mul_le_mul_of_nonneg_right hθsum (by linarith)
  -- `ṽ` satisfies the recurrence of `v`
  have hvtP : TwoSidedPolynomialRecurrence vt Pv := by
    rw [twoSidedPolynomialRecurrence_iff_aeval, hvt, ← Module.End.mul_apply, ← map_mul,
      mul_comm, map_mul, Module.End.mul_apply,
      twoSidedPolynomialRecurrence_iff_aeval.mp hPv.2.1, map_zero]
  -- a nonnegative threshold
  set η' := max η 0 with hη'
  have hη'0 : 0 ≤ η' := le_max_right _ _
  have hη'σ : η' ≤ σ / 32 := max_le h₁ (by positivity)
  have hroots' : ∀ x ∈ Pv.roots, Real.exp (-η') ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp η' := by
    intro x hx
    have h := hroots x hx
    have hη : 0 ≤ η := by
      by_contra hneg
      have : Real.exp η < Real.exp (-η) := Real.exp_lt_exp.mpr (by linarith)
      linarith [h.1, h.2]
    rw [hη', max_eq_left hη]; exact h
  have henv := envelope_bound hPv.1 hvtP hη'0 hroots' Ahat (hPv.2.2 _ hA) ha hA0 haU
    hVt0 hblock
  set h := intHeight Ahat with hh
  have hh1 : 1 ≤ h := le_max_left _ _
  -- the series `w_k = ∑_j κ_j ṽ_{k+j}`
  set κ : ℕ → ℂ := rationalCoeff 1 Θ with hκdef
  set G' : ℕ → ℝ := fun b₀ ↦ Vt * Real.sqrt (a₀ * (b₀ + 1)) *
    Real.exp (h + η' * b₀ + σ * b₀ / 16 + 32 * h / σ) with hG'
  have hG'0 : ∀ b₀, 0 ≤ G' b₀ := fun b₀ ↦ by positivity
  have hgrowth : ∀ b₀ j : ℕ, N + 1 ≤ b₀ →
      predEnvelope Vt a₀ h η' (b₀ + j) ≤ G' b₀ * Real.exp (5 * σ * j / 32) := by
    intro b₀ j hb
    refine predEnvelope_growth hVt0 (Nat.cast_nonneg _) (by linarith) hσ hη'σ ?_ j
    have : (N : ℝ) + 2 ≤ b₀ + 1 := by
      have : N + 2 ≤ b₀ + 1 := by omega
      exact_mod_cast this
    nlinarith
  have hqexp : ∀ x : ℝ, q ^ x = Real.exp (-σ * x) := fun x ↦ by rw [hqdef, ← Real.exp_mul]
  have hexp_le : ∀ j : ℕ, Real.exp (5 * σ * j / 32) ≤ q ^ (-(j : ℝ) / 4) := by
    intro j
    rw [hqexp]
    apply Real.exp_le_exp.mpr
    have := Nat.cast_nonneg (α := ℝ) j
    nlinarith
  have hterm : ∀ (k : ℤ) (b₀ : ℕ) (j : ℕ), N + 1 ≤ b₀ → blockDist U (k + j) ≤ b₀ + j →
      ‖κ j * vt (k + j)‖ ≤ G' b₀ * (‖κ j‖ * q ^ (-(j : ℝ) / 4)) := by
    intro k b₀ j hb hd
    rw [norm_mul]
    have h1 := henv (k + j)
    have h2 := predEnvelope_mono hVt0 (Nat.cast_nonneg (α := ℝ) a₀) (by linarith : (0 : ℝ) ≤ h)
      hη'0 hd
    have h3 := hgrowth b₀ j hb
    calc ‖κ j‖ * ‖vt (k + j)‖ ≤ ‖κ j‖ * (G' b₀ * Real.exp (5 * σ * j / 32)) :=
          mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) (norm_nonneg _)
      _ ≤ ‖κ j‖ * (G' b₀ * q ^ (-(j : ℝ) / 4)) := by
          gcongr
          exact hexp_le j
      _ = _ := by ring
  have hsum : ∀ k : ℤ, Summable fun j : ℕ ↦ κ j * vt (k + j) := fun k ↦
    Summable.of_norm_bounded (hκs.mul_left (G' (k.natAbs + N + 1)))
      (fun j ↦ hterm k _ j (by omega) (by unfold blockDist; omega))
  -- `Θ` and `P_v` are coprime
  set W := q ^ (-(1 : ℝ) / 4) with hW
  have hWj : ∀ j : ℕ, W ^ j = q ^ (-(j : ℝ) / 4) := by
    intro j; rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; ring
  have hcop : IsCoprime Pv Θ := isCoprime_of_roots_small hPv.1 (fun x hx ↦ by
    apply eval_ne_zero_of_small_tail Θ hΘ0 hΘN (W := W)
    · simp only [hWj]; linarith
    · rw [hW, hqexp]
      refine (hroots' x hx).2.trans (Real.exp_le_exp.mpr ?_)
      linarith)
  have hvw := series_identity hPv.2.1 hΘ0 hcop hsum
  set w : ℤ → ℂ := fun k ↦ ∑' j : ℕ, κ j * vt (k + j) with hw
  -- the bound on `v`
  set V := separationV H h a₀ N σ with hVdef
  have hHV : H ≤ V := by
    rw [hVdef, separationV]
    have h1 : 1 ≤ Real.exp h := Real.one_le_exp (by linarith)
    have h2 : 1 ≤ Real.sqrt (a₀ * (N + 2)) := Real.one_le_sqrt.mpr (by
      have : (1 : ℝ) ≤ a₀ := by exact_mod_cast ha
      nlinarith)
    have h3 : 1 ≤ Real.exp (σ * (N + 1) / 8 + 64 * h / σ) := Real.one_le_exp (by positivity)
    have : 1 ≤ Real.exp h * Real.sqrt (a₀ * (N + 2)) * Real.exp (σ * (N + 1) / 8 + 64 * h / σ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    nlinarith
  have hvbound : ∀ k : ℕ, k ≤ B → ‖v k‖ ≤ V := by
    intro k hk
    rw [hvw]
    have hk' : ∀ j : ℕ, ‖κ j * vt (k + j)‖ ≤ G' (N + 1) * (‖κ j‖ * q ^ (-(j : ℝ) / 4)) :=
      fun j ↦ hterm k (N + 1) j le_rfl (by unfold blockDist; omega)
    have hns : Summable fun j : ℕ ↦ ‖κ j * vt (k + j)‖ :=
      Summable.of_nonneg_of_le (fun j ↦ norm_nonneg _) hk' (hκs.mul_left _)
    calc ‖w k‖ ≤ ∑' j : ℕ, ‖κ j * vt (k + j)‖ := norm_tsum_le_tsum_norm hns
      _ ≤ ∑' j : ℕ, G' (N + 1) * (‖κ j‖ * q ^ (-(j : ℝ) / 4)) :=
          hns.tsum_le_tsum hk' (hκs.mul_left _)
      _ = G' (N + 1) * ∑' j : ℕ, ‖κ j‖ * q ^ (-(j : ℝ) / 4) := tsum_mul_left
      _ ≤ G' (N + 1) * (8 / 7) := mul_le_mul_of_nonneg_left hκ (hG'0 _)
      _ ≤ V := separation_arith hH hh1 hσ hε12 hη'σ
  refine ⟨hvbound, fun k hk ↦ ?_⟩
  -- the bound on `ω`
  have hωbd : ∀ k : ℤ, 1 ≤ k → k ≤ B → ‖ω k‖ ≤ 2 * V := by
    intro k hk1 hkB
    have h1 := hY k.toNat (by omega) (by omega)
    have h2 := hvbound k.toNat (by omega)
    rw [show ((k.toNat : ℕ) : ℤ) = k by omega] at h1 h2
    calc ‖ω k‖ = ‖(v k + ω k) - v k‖ := by ring_nf
      _ ≤ ‖v k + ω k‖ + ‖v k‖ := norm_sub_le _ _
      _ ≤ H + V := add_le_add h1 h2
      _ ≤ 2 * V := by linarith
  have hωD : TwoSidedPolynomialRecurrence ω (modelDen a) := by rwa [← hDa]
  have h₃' : 16 ^ K * q ^ B ≤ 1 / 2 := by
    rw [hqdef, ← Real.exp_nat_mul, show (B : ℝ) * -σ = -σ * B by ring]; exact h₃
  have hdec := omega_decay hq4 hq1 a haq hωD (by linarith [hHV]) hωbd h₃' k hk
  have hsqq : Real.sqrt q ^ (B - k).toNat = Real.exp (-σ * (B - k) / 2) := by
    have e1 : Real.sqrt q = Real.exp (-σ / 2) := by
      have : q = Real.exp (-σ / 2) ^ 2 := by
        rw [hqdef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [this, Real.sqrt_sq (Real.exp_pos _).le]
    have e2 : (((B - k).toNat : ℕ) : ℝ) = (B : ℝ) - k := by
      have : (((B - k).toNat : ℕ) : ℤ) = B - k := by omega
      exact_mod_cast this
    rw [e1, ← Real.exp_nat_mul, e2]; congr 1; ring
  rw [hsqq] at hdec
  exact hdec

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.boundary_mode_separation__sol := @SymBoolFunc.boundary_mode_separation__sol

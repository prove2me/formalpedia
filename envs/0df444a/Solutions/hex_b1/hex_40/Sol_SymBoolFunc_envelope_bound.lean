-- Prove2me | solution 1 for SymBoolFunc.envelope_bound
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:57.545734+00:00
-- url     : https://prove2.me/submissions/78774f65-0e9d-417c-a8d1-0d2936b6f857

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
import Theorems.hex_01.hex_b7.Thm_SymBoolFunc_prediction_left

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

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
open scoped ComplexConjugate

theorem predictionBound_le_envelope {V h η : ℝ} (hV : 0 ≤ V) (a b : ℕ) :
    predictionBound V a b h η ≤ predEnvelope V a h η b := by
  unfold predictionBound predEnvelope
  gcongr
  linarith

theorem le_envelope_zero {V a h η : ℝ} (hV : 0 ≤ V) (ha : 1 ≤ a) (hh : 0 ≤ h) :
    V ≤ predEnvelope V a h η 0 := by
  unfold predEnvelope
  simp only [Nat.cast_zero, zero_add, mul_one, mul_zero, add_zero, Real.sqrt_zero]
  have h1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha
  have h2 : 1 ≤ Real.exp h := Real.one_le_exp hh
  nlinarith [mul_le_mul h1 h2 zero_le_one (by linarith)]

/-- A sequence annihilated by `P ∣ Â`, bounded by `V₀` on a block of `U ≥ a` integers, is bounded
everywhere by the prediction envelope of its distance from the block. -/
theorem envelope_bound__sol {y : ℤ → ℂ} {P : ℂ[X]} (hPm : P.Monic)
    (hyP : TwoSidedPolynomialRecurrence y P) {η : ℝ} (hη : 0 ≤ η)
    (hroots : ∀ a ∈ P.roots, Real.exp (-η) ≤ ‖a‖ ∧ ‖a‖ ≤ Real.exp η)
    (Ahat : ℤ[X]) (hPA : P ∣ Ahat.map (Int.castRingHom ℂ)) (ha : 1 ≤ Ahat.natDegree)
    (hA0 : Ahat.coeff 0 ≠ 0) {U : ℕ} (hU : Ahat.natDegree ≤ U) {V₀ : ℝ} (hV₀ : 0 ≤ V₀)
    (hblock : ∀ k : ℤ, 1 ≤ k → k ≤ U → ‖y k‖ ≤ V₀) (m : ℤ) :
    ‖y m‖ ≤ predEnvelope V₀ Ahat.natDegree (intHeight Ahat) η (blockDist U m) := by
  set Ac := Ahat.map (Int.castRingHom ℂ) with hAc
  set a := Ahat.natDegree
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hdeg : Ac.natDegree = a := natDegree_map_eq_of_injective hinj _
  have hAne : Ahat ≠ 0 := by rintro rfl; simp at hA0
  have hAc0 : 1 ≤ ‖Ac.coeff 0‖ := by
    rw [hAc, coeff_map, eq_intCast, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hA0
  have hAc0' : Ac.coeff 0 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hAc0; norm_num at hAc0
  have hAcne : Ac ≠ 0 := fun h0 ↦ hAc0' (by rw [h0, coeff_zero])
  have hAcl : 1 ≤ ‖Ac.leadingCoeff‖ := by
    rw [hAc, leadingCoeff_map_of_injective hinj, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hAne)
  have hh : 1 ≤ intHeight Ahat := le_max_left _ _
  have hAh : coeffL1Norm Ac ≤ Real.exp (intHeight Ahat) :=
    calc coeffL1Norm Ac = Real.exp (Real.log (coeffL1Norm Ac)) :=
          (Real.exp_log (coeffL1Norm_pos hAcne)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_max_right _ _)
  have hh0 : 0 ≤ intHeight Ahat := by linarith
  by_cases hm1 : m < 1
  · -- to the left of the block
    set b := (1 - m).toNat with hb
    have hb1 : 1 ≤ b := by omega
    have hdist : blockDist U m = b := by unfold blockDist; omega
    have key := prediction_left hPm hyP hη (fun x hx ↦ (hroots x hx).1) Ac hPA
      (by rw [hdeg]; exact ha) hAc0 hh hAh (V := V₀) 1 (fun i hi ↦ by
        rw [hdeg] at hi; exact hblock _ (by omega) (by omega)) b hb1
    rw [show (1 : ℤ) - b = m by omega, hdeg] at key
    rw [hdist]
    exact key.trans (predictionBound_le_envelope hV₀ a b)
  by_cases hmU : (U : ℤ) < m
  · -- to the right of the block
    set b := (m - U).toNat with hb
    have hb1 : 1 ≤ b := by omega
    have hdist : blockDist U m = b := by unfold blockDist; omega
    have key := prediction_right hPm hyP hη (fun x hx ↦ (hroots x hx).2) Ac hPA
      (by rw [hdeg]; exact ha) hAc0' hAcl hh hAh (V := V₀) ((U : ℤ) - a + 1) (fun i hi ↦ by
        rw [hdeg] at hi; exact hblock _ (by omega) (by omega)) b hb1
    rw [hdeg, show (U : ℤ) - a + 1 + ((a - 1 : ℕ) : ℤ) + b = m by omega] at key
    rw [hdist]
    exact key.trans (predictionBound_le_envelope hV₀ a b)
  · -- on the block
    have hdist : blockDist U m = 0 := by unfold blockDist; omega
    rw [hdist]
    exact (hblock m (by omega) (by omega)).trans
      (le_envelope_zero hV₀ (by exact_mod_cast ha) hh0)

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.envelope_bound__sol := @SymBoolFunc.envelope_bound__sol

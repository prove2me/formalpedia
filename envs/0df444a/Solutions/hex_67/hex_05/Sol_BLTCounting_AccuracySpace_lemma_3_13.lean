-- Prove2me | solution 1 for BLTCounting.AccuracySpace.lemma_3_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:17:16.705414+00:00
-- url     : https://prove2.me/submissions/b5310602-b03b-4f1a-8632-5ac164d6dad8

import Mathlib
import Definitions.hex_ac.hex_8f.Def_BLTCounting_AccuracySpace_FourierKernel

open Matrix Complex
open scoped ComplexOrder
open ComplexConjugate

namespace BLTCounting.AccuracySpace.L313

lemma bandCoeff_neg (θ : ℝ) (p : ℤ) : bandCoeff θ (-p) = bandCoeff θ p := by
  unfold bandCoeff
  by_cases hp : p = 0
  · simp [hp]
  · have : -p ≠ 0 := neg_ne_zero.mpr hp
    rw [if_neg hp, if_neg this]
    push_cast
    rw [neg_mul, Real.sin_neg, mul_neg, neg_div_neg_eq]


lemma integral_cexp_real (m θ : ℝ) :
    (∫ x in (-θ)..θ, cexp (I * (m : ℂ) * x)) =
      ((if m = 0 then 2 * θ else 2 * Real.sin (m * θ) / m : ℝ) : ℂ) := by
  split_ifs with hm
  · subst hm; simp; ring
  · have hc : I * (m : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hm)
    rw [integral_exp_mul_complex hc]
    have h1 : I * (m : ℂ) * (θ : ℂ) = ((m * θ : ℝ) : ℂ) * I := by push_cast; ring
    have h2 : I * (m : ℂ) * ((-θ : ℝ) : ℂ) = ((-(m * θ) : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1, h2, exp_mul_I, exp_mul_I]
    have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    field_simp
    ring

lemma bandMatrix_apply (K : ℕ) (θ : ℝ) (i j : Fin K) :
    bandMatrix K θ i j = ((bandCoeff θ (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) : ℝ) : ℂ) := by
  unfold bandMatrix
  rw [Matrix.of_apply]
  have : ((i : ℕ) : ℂ) - ((j : ℕ) : ℂ) = (((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, integral_cexp_real]
  unfold bandCoeff
  by_cases hp : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = 0
  · have : ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hp
    rw [if_pos this, if_pos hp]
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp
  · have : ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hp
    rw [if_neg this, if_neg hp]
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp


/-- the trigonometric polynomial used in the quadratic form -/
noncomputable def vpoly {K : ℕ} (u : Fin K → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Fin K, u j * cexp (-(I * ((j : ℕ) : ℂ) * x))

lemma vpoly_continuous {K : ℕ} (u : Fin K → ℂ) : Continuous (vpoly u) := by
  unfold vpoly; fun_prop

lemma normSq_vpoly {K : ℕ} (u : Fin K → ℂ) (x : ℝ) :
    ((‖vpoly u x‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin K, ∑ j : Fin K,
      star (u i) * u j * cexp (I * (((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)) * x) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  unfold vpoly
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← Complex.exp_conj]
  have : conj (-(I * ((i : ℕ) : ℂ) * (x : ℂ))) = I * ((i : ℕ) : ℂ) * (x : ℂ) := by
    simp
  rw [this]
  have e : cexp (I * (((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)) * x) =
      cexp (I * ((i : ℕ) : ℂ) * x) * cexp (-(I * ((j : ℕ) : ℂ) * x)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e]
  simp only [RCLike.star_def]
  ring

lemma quadForm (K : ℕ) (θ : ℝ) (u : Fin K → ℂ) :
    star u ⬝ᵥ (bandMatrix K θ *ᵥ u) =
      (((1 / (2 * Real.pi)) * ∫ x in (-θ)..θ, ‖vpoly u x‖ ^ 2 : ℝ) : ℂ) := by
  have hint : ∀ i j : Fin K, IntervalIntegrable
      (fun x : ℝ => star (u i) * u j * cexp (I * (((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)) * x))
      MeasureTheory.volume (-θ) θ := by
    intro i j
    apply Continuous.intervalIntegrable
    fun_prop
  push_cast
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [normSq_vpoly]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _ => hint _ j)]
  simp_rw [intervalIntegral.integral_const_mul]
  unfold dotProduct mulVec bandMatrix dotProduct
  simp only [Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply]
  push_cast
  ring

lemma bandMatrix_pi (K : ℕ) : bandMatrix K Real.pi = 1 := by
  ext i j
  rw [bandMatrix_apply, Matrix.one_apply]
  unfold bandCoeff
  by_cases hij : i = j
  · subst hij
    simp [Real.pi_ne_zero]
  · have hp : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
      intro h; apply hij; ext; omega
    rw [if_neg hp, if_neg hij]
    have : Real.sin (((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi) = 0 :=
      Real.sin_int_mul_pi _
    rw [this]; simp

lemma bandMatrix_herm (K : ℕ) (θ : ℝ) : (bandMatrix K θ).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  rw [bandMatrix_apply, bandMatrix_apply, Complex.star_def, Complex.conj_ofReal]
  rw [show ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = -(((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) by ring, bandCoeff_neg]

lemma bandMatrix_psd (K : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) : (bandMatrix K θ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (bandMatrix_herm K θ) fun u => ?_
  rw [quadForm, Complex.zero_le_real]
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by linarith)
  intro x _; positivity

lemma one_sub_bandMatrix_psd (K : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    (1 - bandMatrix K θ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one.sub (bandMatrix_herm K θ))
    fun u => ?_
  rw [← bandMatrix_pi K, sub_mulVec, dotProduct_sub, quadForm, quadForm, ← ofReal_sub,
    Complex.zero_le_real, ← mul_sub]
  apply mul_nonneg (by positivity)
  have hc : ∀ a b : ℝ, IntervalIntegrable (fun x => ‖vpoly u x‖ ^ 2) MeasureTheory.volume a b :=
    fun a b => (by have := vpoly_continuous u; fun_prop : Continuous fun x => ‖vpoly u x‖ ^ 2).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc (-Real.pi) (-θ)) (hc (-θ) Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (hc (-θ) θ) (hc θ Real.pi)]
  have h1 : 0 ≤ ∫ x in (-Real.pi)..(-θ), ‖vpoly u x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => by positivity)
  have h2 : 0 ≤ ∫ x in θ..Real.pi, ‖vpoly u x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => by positivity)
  linarith

lemma sum_sin_sq (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    HasSum (fun n : ℕ => Real.sin (n * θ) ^ 2 / (n : ℝ) ^ 2) (θ * (Real.pi - θ) / 2) := by
  have hx : θ / Real.pi ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one Real.pi_pos]; exact hπ
  have h1 := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have h2 := hasSum_zeta_two
  have h3 := (h2.sub h1).div_const 2
  have e1 : (fun n : ℕ => Real.sin (n * θ) ^ 2 / (n : ℝ) ^ 2) = fun i : ℕ =>
      (1 / (i : ℝ) ^ 2 - 1 / (i : ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * i * (θ / Real.pi))) / 2 := by
    funext n
    have : Real.cos (2 * Real.pi * n * (θ / Real.pi)) = Real.cos (2 * (n * θ)) := by
      congr 1; field_simp
    rw [this, Real.cos_two_mul, Real.cos_sq']
    ring
  have hb : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (θ / Real.pi)
      = (θ / Real.pi) ^ 2 - θ / Real.pi + 6⁻¹ := bernoulliFun_two _
  have e2 : θ * (Real.pi - θ) / 2 = (Real.pi ^ 2 / 6 -
        (-1) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℝ) *
          (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (θ / Real.pi)) / 2 := by
    rw [hb]
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    simp only [Nat.factorial]
    field_simp
    ring
  rw [e1, e2]
  exact h3

lemma hasSum_bandCoeff_sq (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    HasSum (fun p : ℤ => |bandCoeff θ p| ^ 2) (bandCoeff θ 0) := by
  have hS := (sum_sin_sq θ h0.le hπ).div_const (Real.pi ^ 2)
  have hpos : ∀ n : ℕ, |bandCoeff θ ((n : ℤ) + 1)| ^ 2
      = Real.sin (((n + 1 : ℕ) : ℝ) * θ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2 := by
    intro n
    unfold bandCoeff
    rw [if_neg (by omega), sq_abs]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  have hA : HasSum (fun n : ℕ => |bandCoeff θ ((n : ℤ) + 1)| ^ 2)
      (θ * (Real.pi - θ) / 2 / Real.pi ^ 2) := by
    rw [funext hpos]
    have := (hasSum_nat_add_iff' 1).mpr hS
    simpa only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, Real.sin_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] using this
  have hB : HasSum (fun n : ℕ => |bandCoeff θ (n : ℤ)| ^ 2)
      (θ * (Real.pi - θ) / 2 / Real.pi ^ 2 + |bandCoeff θ 0| ^ 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_sub_cancel_right]
    push_cast
    exact hA
  have hC : HasSum (fun n : ℕ => |bandCoeff θ (-((n : ℤ) + 1))| ^ 2)
      (θ * (Real.pi - θ) / 2 / Real.pi ^ 2) := by
    simp only [bandCoeff_neg]
    exact hA
  have e : bandCoeff θ 0 = θ * (Real.pi - θ) / 2 / Real.pi ^ 2 + |bandCoeff θ 0| ^ 2 +
      θ * (Real.pi - θ) / 2 / Real.pi ^ 2 := by
    unfold bandCoeff
    simp only [if_true, sq_abs]
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [e]
  exact hB.of_nat_of_neg_add_one hC


lemma sum_reflect_shift (F : ℤ → ℝ) (K : ℕ) :
    ∑ j ∈ Finset.range K, F ((K : ℤ) - j) = ∑ p ∈ Finset.Ico 1 (K + 1), F p := by
  rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  congr 1
  push_cast [Nat.sub_sub, show j ≤ K - 1 by omega, show 1 + j ≤ K by omega]
  omega

lemma double_sum_even (F : ℤ → ℝ) (hF : ∀ p, F (-p) = F p) (K : ℕ) :
    ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, F ((i : ℤ) - j) =
      K * F 0 + 2 * ∑ p ∈ Finset.Ico 1 K, ((K : ℝ) - p) * F p := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih]
    have h1 : ∑ i ∈ Finset.range K, F ((i : ℤ) - (K : ℤ)) =
        ∑ j ∈ Finset.range K, F ((K : ℤ) - j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hF]; congr 1; ring
    rw [h1, sum_reflect_shift]
    have h2 : ∑ p ∈ Finset.Ico 1 (K + 1), (((K + 1 : ℕ) : ℝ) - p) * F p =
        ∑ p ∈ Finset.Ico 1 K, ((K : ℝ) - p) * F p + ∑ p ∈ Finset.Ico 1 (K + 1), F p := by
      rcases Nat.eq_zero_or_pos K with hK | hK
      · subst hK; simp
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ K), Finset.sum_Ico_succ_top (by omega : 1 ≤ K)]
      push_cast
      have : ∑ x ∈ Finset.Ico 1 K, ((K : ℝ) + 1 - x) * F x =
          ∑ x ∈ Finset.Ico 1 K, (((K : ℝ) - x) * F x + F x) :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [this, Finset.sum_add_distrib]
      ring
    rw [h2]
    simp only [sub_self]
    push_cast
    ring


lemma trace_band (K : ℕ) (θ : ℝ) :
    (bandMatrix K θ).trace = (((K : ℝ) * bandCoeff θ 0 : ℝ) : ℂ) := by
  unfold Matrix.trace
  simp only [Matrix.diag, bandMatrix_apply, sub_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma trace_band_sq (K : ℕ) (θ : ℝ) :
    (bandMatrix K θ * bandMatrix K θ).trace =
      (((K : ℝ) * |bandCoeff θ 0| ^ 2 +
        2 * ∑ p ∈ Finset.Ico 1 K, ((K : ℝ) - p) * |bandCoeff θ (p : ℤ)| ^ 2 : ℝ) : ℂ) := by
  have hF : ∀ p : ℤ, |bandCoeff θ (-p)| ^ 2 = |bandCoeff θ p| ^ 2 := fun p => by rw [bandCoeff_neg]
  rw [← double_sum_even (fun p => |bandCoeff θ p| ^ 2) hF K]
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply, bandMatrix_apply]
  push_cast
  have e : ∀ i j : Fin K, ((bandCoeff θ (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) : ℝ) : ℂ) *
      ((bandCoeff θ (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) : ℝ) : ℂ) =
      (((|bandCoeff θ (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))| ^ 2 : ℝ)) : ℂ) := by
    intro i j
    rw [show ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = -(((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) by ring,
      bandCoeff_neg, sq_abs]
    push_cast; ring
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin K,
    (((|bandCoeff θ ((i : ℤ) - ((j : ℕ) : ℤ))| ^ 2 : ℝ)) : ℂ)) K]
  rw [Finset.sum_congr rfl fun (i : ℕ) _ => Fin.sum_univ_eq_sum_range
    (fun j => (((|bandCoeff θ ((i : ℤ) - (j : ℤ))| ^ 2 : ℝ)) : ℂ)) K]
  push_cast
  rfl

end BLTCounting.AccuracySpace.L313

open BLTCounting.AccuracySpace BLTCounting.AccuracySpace.L313 in
theorem solution (K : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ ≤ Real.pi) :
    ((bandMatrix K θ).PosSemidef ∧ (1 - bandMatrix K θ).PosSemidef) ∧
      ((bandMatrix K θ).trace = (((K : ℝ) * θ / Real.pi : ℝ) : ℂ) ∧
        (bandMatrix K θ).trace = (((K : ℝ) * bandCoeff θ 0 : ℝ) : ℂ) ∧
        HasSum (fun p : ℤ => |bandCoeff θ p| ^ 2) (bandCoeff θ 0)) ∧
      (bandMatrix K θ * bandMatrix K θ).trace =
        (((K : ℝ) * |bandCoeff θ 0| ^ 2 +
          2 * ∑ p ∈ Finset.Ico 1 K, ((K : ℝ) - p) * |bandCoeff θ (p : ℤ)| ^ 2 : ℝ) : ℂ) := by
  refine ⟨⟨bandMatrix_psd K θ hθ0.le, one_sub_bandMatrix_psd K θ hθ0.le hθπ⟩,
    ⟨?_, trace_band K θ, hasSum_bandCoeff_sq θ hθ0 hθπ⟩, trace_band_sq K θ⟩
  rw [trace_band]
  unfold bandCoeff
  push_cast; ring

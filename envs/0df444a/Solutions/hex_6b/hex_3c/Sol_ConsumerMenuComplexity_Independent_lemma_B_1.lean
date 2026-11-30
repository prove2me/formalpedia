-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:45:43.833137+00:00
-- url     : https://prove2.me/submissions/7fade7ce-4974-4697-99a0-7042044f5bcb

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
import Theorems.hex_e7.hex_67.Thm_ConsumerMenuComplexity_Independent_lagrangian_structured_formula
import Theorems.hex_43.hex_e4.Thm_ConsumerMenuComplexity_Independent_target_menu_facts
open MeasureTheory
open scoped NNReal ENNReal

namespace ConsumerMenuComplexity.Independent
namespace B1Aux
open Basics

noncomputable def gE (u : ℝ) : ℝ := if u ≤ 1 then u ^ 2 / 2 else u - 1 / 2

lemma E_eq (u : ℝ) (hu : 0 ≤ u) :
    ∫ w in Set.Ioo (0:ℝ) 1, max (u - 1 * w) 0 = gE u := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  unfold gE
  have hlin : ∀ a b : ℝ, ∫ w in a..b, (u - w) = (b - a) * u - (b ^ 2 - a ^ 2) / 2 := by
    intro a b
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    simp
  split_ifs with h
  · have hc : Continuous (fun w : ℝ => max (u - 1 * w) 0) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := u) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have h1 : ∫ w in (0:ℝ)..u, max (u - 1 * w) 0 = ∫ w in (0:ℝ)..u, (u - w) := by
      apply intervalIntegral.integral_congr
      intro w hw; rw [Set.uIcc_of_le hu] at hw
      simp only; rw [max_eq_left (by linarith [hw.2])]; ring
    have h2 : ∫ w in u..1, max (u - 1 * w) 0 = ∫ w in u..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro w hw; rw [Set.uIcc_of_le h] at hw
      simp only; rw [max_eq_right (by linarith [hw.1])]
    rw [h1, h2, hlin]; simp; ring
  · push Not at h
    have h1 : ∫ w in (0:ℝ)..1, max (u - 1 * w) 0 = ∫ w in (0:ℝ)..1, (u - w) := by
      apply intervalIntegral.integral_congr
      intro w hw; rw [Set.uIcc_of_le zero_le_one] at hw
      simp only; rw [max_eq_left (by linarith [hw.2])]; ring
    rw [h1, hlin]; ring

lemma pt_lt2 {A F c r : ℝ} (hF : 0 < F) (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1)
    (hA : A * r + c * F = 0) {u : ℝ} (_hu : 0 ≤ u) :
    A * gE u + c * F * min 1 u ≤ A * gE r + c * F * min 1 r ∧
    (A * gE u + c * F * min 1 u = A * gE r + c * F * min 1 r → u = r) := by
  have hgr : gE r = r ^ 2 / 2 := if_pos hr1.le
  have hmr : min 1 r = r := min_eq_right hr1.le
  rw [hgr, hmr]
  have hcF : 0 < c * F := mul_pos hc hF
  by_cases hu1 : u ≤ 1
  · have hgu : gE u = u ^ 2 / 2 := if_pos hu1
    have hmu : min 1 u = u := min_eq_right hu1
    rw [hgu, hmu]
    have key : r * ((A * (r ^ 2 / 2) + c * F * r) - (A * (u ^ 2 / 2) + c * F * u)) =
        c * F * (u - r) ^ 2 / 2 := by linear_combination (r ^ 2 / 2 - u ^ 2 / 2) * hA
    have hnn : 0 ≤ c * F * (u - r) ^ 2 / 2 := by positivity
    refine ⟨by nlinarith, fun heq => ?_⟩
    have hd : (A * (r ^ 2 / 2) + c * F * r) - (A * (u ^ 2 / 2) + c * F * u) = 0 := by linarith
    rw [hd, mul_zero] at key
    have h2 : (u - r) ^ 2 = 0 := by nlinarith [sq_nonneg (u - r)]
    have := pow_eq_zero_iff (two_ne_zero) |>.1 h2
    linarith
  · push Not at hu1
    have hgu : gE u = u - 1 / 2 := if_neg (not_le.2 hu1)
    have hmu : min 1 u = 1 := min_eq_left hu1.le
    rw [hgu, hmu]
    have key : r * ((A * (r ^ 2 / 2) + c * F * r) - (A * (u - 1 / 2) + c * F * 1)) =
        c * F * ((r - 1) ^ 2 / 2 + (u - 1)) := by
      linear_combination (r ^ 2 / 2 - (u - 1 / 2)) * hA
    have hpos : 0 < c * F * ((r - 1) ^ 2 / 2 + (u - 1)) := by
      apply mul_pos hcF; nlinarith [sq_nonneg (r - 1)]
    refine ⟨by nlinarith, fun heq => ?_⟩
    exfalso
    have hd : (A * (r ^ 2 / 2) + c * F * r) - (A * (u - 1 / 2) + c * F * 1) = 0 := by linarith
    rw [hd, mul_zero] at key
    linarith

lemma continuous_axis {M : Mechanism} (hM : Admissible M) :
    Continuous (fun t : ℝ => utility M (typeAt t.toNNReal 0)) := by
  have : LipschitzWith 1 (fun t : ℝ => utility M (typeAt t.toNNReal 0)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    refine (utility_lip0 hM 0 t.toNNReal s.toNNReal).trans ?_
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    exact abs_max_sub_max_le_abs s t 0
  exact this.continuous

end B1Aux
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.Basics
  ConsumerMenuComplexity.Independent.B1Aux

theorem solution (f : ℝ → ℝ) (hf : IsDensity f) (hF1 : F1 f) (hF2 : F2 f)
    (c : ℝ) (hc : 0 < c ∧ c < 1) (hF3 : F3 f c) (hF4 : F4 f) :
    StructuredOptimal (productLaw (densityLaw f) uniformLaw) c 1 targetMenu targetMechanism ∧
    ∀ (S : Set ConsumerMenuComplexity.Independent.Option) (M : Mechanism),
      StructuredOptimal (productLaw (densityLaw f) uniformLaw) c 1 S M →
      ∀ a : ℝ≥0, 0 < a → a < 2 → utility M (typeAt a 0) = targetUtility a := by
  obtain ⟨hVM, hAdm, hSel, hStr, -, hUaxis⟩ := target_menu_facts
  have h3' : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioo 0 2 →
      (f t + deriv f t) * targetUtility t + c * f t = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).1 hF3.2
  have h4' : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioi 2 → f t + deriv f t = 0 :=
    (ae_restrict_iff' measurableSet_Ioi).1 hF4
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 2 := by
    rw [ae_iff]; simp
  -- pointwise maximization of the integrand
  have hgood : ∀ᵐ t ∂(volume : Measure ℝ), 0 < t →
      (∀ u, 0 ≤ u → (f t + deriv f t) * gE u + c * f t * min 1 u ≤
        (f t + deriv f t) * gE (targetUtility t) + c * f t * min 1 (targetUtility t)) ∧
      (t < 2 → ∀ u, 0 ≤ u → (f t + deriv f t) * gE u + c * f t * min 1 u =
        (f t + deriv f t) * gE (targetUtility t) + c * f t * min 1 (targetUtility t) →
        u = targetUtility t) := by
    filter_upwards [h3', h4', hne] with t h3 h4 h2 ht0
    rcases lt_or_gt_of_ne h2 with hlt | hgt
    · have hr : targetUtility t = t / 4 + t ^ 2 / 8 := if_pos hlt.le
      have hr0 : 0 < targetUtility t := by rw [hr]; positivity
      have hr1 : targetUtility t < 1 := by rw [hr]; nlinarith
      have hF : 0 < f t := hF3.1 t ht0 hlt
      have hA := h3 ⟨ht0, hlt⟩
      exact ⟨fun u hu => (pt_lt2 hF hc.1 hr0 hr1 hA hu).1,
        fun _ u hu heq => (pt_lt2 hF hc.1 hr0 hr1 hA hu).2 heq⟩
    · have hA := h4 hgt
      have hr : targetUtility t = t - 1 := if_neg (not_le.2 hgt)
      have hm : min 1 (targetUtility t) = 1 := min_eq_left (by rw [hr]; linarith)
      refine ⟨fun u hu => ?_, fun hlt => absurd hlt (not_lt.2 hgt.le)⟩
      rw [hA, hm, zero_mul, zero_mul, zero_add, zero_add, mul_one]
      have := hf.2.1 t
      have : min 1 u ≤ 1 := min_le_left _ _
      have : 0 ≤ c * f t := mul_nonneg hc.1.le (hf.2.1 t)
      nlinarith
  have hform := fun (S : Set ConsumerMenuComplexity.Independent.Option) (N : Mechanism)
    (hS : ValidMenu S) (hN : Admissible N) (hSel : Selects S N) (hStr : Structured S 1) =>
    lagrangian_structured_formula f hf hF1 hF2 c 1 S N hS hN hSel hStr
  obtain ⟨hIs, hLs⟩ := hform targetMenu targetMechanism hVM hAdm hSel hStr
  -- value of the target integrand
  have hstar : ∀ t : ℝ, 0 < t →
      (f t + deriv f t) * (∫ w in Set.Ioo (0:ℝ) 1,
        max (utility targetMechanism (typeAt t.toNNReal 0) - 1 * w) 0) +
        c * f t * min 1 (utility targetMechanism (typeAt t.toNNReal 0)) =
      (f t + deriv f t) * gE (targetUtility t) + c * f t * min 1 (targetUtility t) := by
    intro t ht0
    rw [E_eq _ (utility_nonneg hAdm _), hUaxis, Real.coe_toNNReal _ ht0.le]
  have hN : ∀ (N : Mechanism), Admissible N → ∀ t : ℝ,
      (f t + deriv f t) * (∫ w in Set.Ioo (0:ℝ) 1,
        max (utility N (typeAt t.toNNReal 0) - 1 * w) 0) +
        c * f t * min 1 (utility N (typeAt t.toNNReal 0)) =
      (f t + deriv f t) * gE (utility N (typeAt t.toNNReal 0)) +
        c * f t * min 1 (utility N (typeAt t.toNNReal 0)) := by
    intro N hN t
    rw [E_eq _ (utility_nonneg hN _)]
  have part1 : StructuredOptimal (productLaw (densityLaw f) uniformLaw) c 1
      targetMenu targetMechanism := by
    refine ⟨hVM, hAdm, hSel, hStr, fun T N hT hNa hSelN hStrN => ?_⟩
    obtain ⟨hIN, hLN⟩ := hform T N hT hNa hSelN hStrN
    rw [hLN, hLs, EReal.coe_le_coe_iff]
    refine (add_le_add_iff_left _).2 (setIntegral_mono_on_ae hIN hIs measurableSet_Ioi ?_)
    filter_upwards [hgood] with t ht ht0
    rw [hN N hNa t, hstar t ht0]
    exact (ht ht0).1 _ (utility_nonneg hNa _)
  refine ⟨part1, fun S M hSO a ha0 ha2 => ?_⟩
  obtain ⟨hS, hM, hSelM, hStrM, hoptM⟩ := hSO
  have h1 := hoptM targetMenu targetMechanism hVM hAdm hSel hStr
  have h2 := part1.2.2.2.2 S M hS hM hSelM hStrM
  obtain ⟨hIM, hLM⟩ := hform S M hS hM hSelM hStrM
  rw [hLM, hLs, EReal.coe_le_coe_iff] at h1 h2
  set FM := fun t : ℝ => (f t + deriv f t) * (∫ w in Set.Ioo (0:ℝ) 1,
        max (utility M (typeAt t.toNNReal 0) - 1 * w) 0) +
        c * f t * min 1 (utility M (typeAt t.toNNReal 0)) with hFM
  set Fs := fun t : ℝ => (f t + deriv f t) * (∫ w in Set.Ioo (0:ℝ) 1,
        max (utility targetMechanism (typeAt t.toNNReal 0) - 1 * w) 0) +
        c * f t * min 1 (utility targetMechanism (typeAt t.toNNReal 0)) with hFs
  have heqI : ∫ t in Set.Ioi (0:ℝ), (Fs t - FM t) = 0 := by
    rw [integral_sub hIs hIM]; linarith
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] (fun t => Fs t - FM t) := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hgood] with t ht ht0
    simp only [Pi.zero_apply, hFM, hFs]
    rw [hN M hM t, hstar t ht0]
    linarith [(ht ht0).1 _ (utility_nonneg hM (typeAt t.toNNReal 0))]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (hIs.sub hIM)).1 heqI
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hz
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioo 0 2 →
      utility M (typeAt t.toNNReal 0) = t / 4 + t ^ 2 / 8 := by
    filter_upwards [hz, hgood] with t hzt ht hmem
    have hzt' := hzt hmem.1
    simp only [Pi.zero_apply, hFM, hFs] at hzt'
    rw [hN M hM t, hstar t hmem.1] at hzt'
    have := (ht hmem.1).2 hmem.2 _ (utility_nonneg hM _) (by linarith)
    rw [this]; exact if_pos hmem.2.le
  -- continuity upgrades a.e. equality to every point of (0,2)
  have ha2' : (a : ℝ) ≤ 2 := by exact_mod_cast ha2.le
  rw [targetUtility, if_pos ha2']
  by_contra hneq
  set U := Set.Ioo (0:ℝ) 2 ∩ {t | utility M (typeAt t.toNNReal 0) ≠ t / 4 + t ^ 2 / 8}
  have hU : IsOpen U := isOpen_Ioo.inter
    (isOpen_ne_fun (continuous_axis hM) (by fun_prop))
  have haU : (a : ℝ) ∈ U := by
    refine ⟨⟨by exact_mod_cast ha0, by exact_mod_cast ha2⟩, ?_⟩
    simp only [Set.mem_ofPred_eq, Real.toNNReal_coe]; exact hneq
  have hnull : volume U = 0 := by
    refine measure_mono_null (fun t ht => ?_) (ae_iff.1 hae)
    intro h; exact ht.2 (h ht.1)
  exact hU.measure_ne_zero volume ⟨_, haU⟩ hnull

-- Prove2me | solution 1 for You2015.Expo.weighted_moment_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:21:09.199266+00:00
-- url     : https://prove2.me/submissions/0f47ce60-2e5b-4956-8743-ca68a75405cd

import Mathlib
import Theorems.hex_f5.hex_28.Thm_You2015_Expo_weighted_dynkin
import Theorems.hex_4b.hex_b4.Thm_You2015_Expo_vbar_hat_bound
import Theorems.hex_e3.hex_2e.Thm_You2015_Expo_sampling_error_bound
import Theorems.hex_f6.hex_6f.Thm_You2015_Expo_h_infinity_stability
import Definitions.hex_8c.hex_a8.Def_You2015_Shared_Basis
import Definitions.hex_05.hex_ad.Def_You2015_Shared_Ito
import Definitions.hex_3a.hex_4f.Def_You2015_Shared_Solution
import Definitions.hex_f8.hex_a6.Def_You2015_Expo_Assumptions
import Definitions.hex_d4.hex_83.Def_You2015_Expo_Constants

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace You2015.Expo.WMB

theorem wmb_real_ibp (γ p q c : ℝ) (hpq : p ≤ q) (hqc : q ≤ c) :
    ∫ z in p..q, Real.exp (γ * z) ≤
      Real.exp (γ * p) * (c - p) + γ * ∫ z in p..q, Real.exp (γ * z) * (c - z) := by
  have hderiv : ∀ z ∈ Set.uIcc p q, HasDerivAt (fun z => Real.exp (γ * z) * (c - z))
      (γ * (Real.exp (γ * z) * (c - z)) - Real.exp (γ * z)) z := by
    intro z _
    have h1 : HasDerivAt (fun z => Real.exp (γ * z)) (Real.exp (γ * z) * γ) z := by
      simpa using ((hasDerivAt_id z).const_mul γ).exp
    have h2 : HasDerivAt (fun z => c - z) (-1) z := by simpa using (hasDerivAt_id z).const_sub c
    exact (h1.mul h2).congr_deriv (by ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul] at hint
  have h0 : 0 ≤ Real.exp (γ * q) * (c - q) := mul_nonneg (Real.exp_pos _).le (by linarith)
  linarith

theorem wmb_lint_eq (γ p q c : ℝ) (hpq : p ≤ q) (hqc : q ≤ c) :
    (∫⁻ z in Set.Icc p q, ENNReal.ofReal (Real.exp (γ * z))) =
        ENNReal.ofReal (∫ z in p..q, Real.exp (γ * z)) ∧
    (∫⁻ z in Set.Icc p q, ENNReal.ofReal (Real.exp (γ * z)) * ENNReal.ofReal (c - z)) =
        ENNReal.ofReal (∫ z in p..q, Real.exp (γ * z) * (c - z)) := by
  constructor
  · rw [intervalIntegral.integral_of_le hpq, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal]
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · exact Filter.Eventually.of_forall fun z => (Real.exp_pos _).le
  · rw [intervalIntegral.integral_of_le hpq, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal]
    · apply setLIntegral_congr_fun measurableSet_Icc
      intro z hz
      simp only
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun z hz => ?_)
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hz.2])

open Classical in
theorem wmb_kernel (γ τ T v : ℝ) (hγ : 0 ≤ γ) (hτ : 0 < τ) :
    (∫⁻ z in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * z)) *
        (if z - τ ≤ v ∧ v ≤ z then 1 else 0)) ≤
      ENNReal.ofReal τ * (ENNReal.ofReal (Real.exp (γ * v)) * (Set.Icc 0 T).indicator 1 v)
      + ENNReal.ofReal (v + τ) * (if v ≤ 0 then 1 else 0)
      + ENNReal.ofReal γ * ∫⁻ z in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * z)) *
          (ENNReal.ofReal (v - z + τ) * (if v ≤ z then 1 else 0)) := by
  set p := max 0 v
  set q := min T (v + τ)
  have hK1 : (∫⁻ z in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * z)) *
        (if z - τ ≤ v ∧ v ≤ z then 1 else 0)) ≤
      ∫⁻ z in Set.Icc p q, ENNReal.ofReal (Real.exp (γ * z)) := by
    calc _ ≤ ∫⁻ z in Set.Icc 0 T, (Set.Icc p q).indicator
            (fun z => ENNReal.ofReal (Real.exp (γ * z))) z := by
          refine setLIntegral_mono' measurableSet_Icc fun z hz => ?_
          simp only [Set.indicator_apply, Set.mem_Icc, p, q, max_le_iff, le_min_iff]
          split_ifs with h1 h2 h2
          · simp
          · exfalso; exact h2 ⟨⟨hz.1, h1.2⟩, hz.2, by linarith [h1.1]⟩
          · simp
          · simp
      _ ≤ ∫⁻ z, (Set.Icc p q).indicator (fun z => ENNReal.ofReal (Real.exp (γ * z))) z :=
          setLIntegral_le_lintegral _ _
      _ = _ := lintegral_indicator measurableSet_Icc _
  by_cases hqp : q < p
  · have : Set.Icc p q = ∅ := Set.Icc_eq_empty (not_le.2 hqp)
    rw [this, Measure.restrict_empty, lintegral_zero_measure] at hK1
    exact hK1.trans (zero_le)
  push Not at hqp
  have hqc : q ≤ v + τ := min_le_right _ _
  have hpq' : Set.Icc p q ⊆ Set.Icc 0 T := Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  obtain ⟨hE1, hE2⟩ := wmb_lint_eq γ p q (v + τ) hqp hqc
  have hibp := wmb_real_ibp γ p q (v + τ) hqp hqc
  have hK2 : ENNReal.ofReal (∫ z in p..q, Real.exp (γ * z) * (v + τ - z)) ≤
      ∫⁻ z in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * z)) *
          (ENNReal.ofReal (v - z + τ) * (if v ≤ z then 1 else 0)) := by
    rw [← hE2]
    calc _ = ∫⁻ z in Set.Icc p q, ENNReal.ofReal (Real.exp (γ * z)) *
          (ENNReal.ofReal (v - z + τ) * (if v ≤ z then 1 else 0)) := by
          refine setLIntegral_congr_fun measurableSet_Icc fun z hz => ?_
          have hvz : v ≤ z := (le_max_right _ _).trans hz.1
          simp only [hvz, if_true, mul_one]
          congr 2; ring
      _ ≤ _ := lintegral_mono_set hpq'
  have hI0 : 0 ≤ ∫ z in p..q, Real.exp (γ * z) * (v + τ - z) :=
    intervalIntegral.integral_nonneg hqp fun z hz =>
      mul_nonneg (Real.exp_pos _).le (by linarith [hz.2])
  have hcp : 0 ≤ v + τ - p := by linarith
  have hbd : ENNReal.ofReal (Real.exp (γ * p) * (v + τ - p)) ≤
      ENNReal.ofReal τ * (ENNReal.ofReal (Real.exp (γ * v)) * (Set.Icc 0 T).indicator 1 v)
      + ENNReal.ofReal (v + τ) * (if v ≤ 0 then 1 else 0) := by
    rcases le_or_gt 0 v with hv | hv
    · have hp : p = v := max_eq_right hv
      have hvT : v ∈ Set.Icc 0 T := ⟨hv, (hp ▸ hqp).trans (min_le_left _ _)⟩
      rw [hp, Set.indicator_of_mem hvT]
      refine le_trans (le_of_eq ?_) le_self_add
      rw [Pi.one_apply, mul_one, ← ENNReal.ofReal_mul hτ.le]
      congr 1; ring
    · have hp : p = 0 := max_eq_left hv.le
      rw [hp, if_pos hv.le, mul_one]
      refine le_trans (le_of_eq ?_) le_add_self
      congr 1; simp
  calc _ ≤ _ := hK1
    _ = ENNReal.ofReal (∫ z in p..q, Real.exp (γ * z)) := hE1
    _ ≤ ENNReal.ofReal (Real.exp (γ * p) * (v + τ - p) +
          γ * ∫ z in p..q, Real.exp (γ * z) * (v + τ - z)) := ENNReal.ofReal_le_ofReal hibp
    _ = ENNReal.ofReal (Real.exp (γ * p) * (v + τ - p)) +
          ENNReal.ofReal γ * ENNReal.ofReal (∫ z in p..q, Real.exp (γ * z) * (v + τ - z)) := by
        rw [ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hcp) (mul_nonneg hγ hI0),
          ENNReal.ofReal_mul hγ]
    _ ≤ _ := add_le_add hbd (by gcongr)

theorem wmb_swap {b w : ℝ → ℝ≥0∞} (hb : Measurable b) (hw : Measurable w)
    {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) (A : Set ℝ) :
    ∫⁻ z in A, w z * ∫⁻ s, b s * G z s = ∫⁻ s, b s * ∫⁻ z in A, w z * G z s := by
  have h1 : ∀ z, w z * ∫⁻ s, b s * G z s = ∫⁻ s, w z * (b s * G z s) := fun z =>
    (lintegral_const_mul _ (hb.mul (hG.comp measurable_prodMk_left))).symm
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · congr 1; funext s
    have hm : Measurable (fun z => w z * G z s) := hw.mul (hG.comp measurable_prodMk_right)
    rw [← lintegral_const_mul _ hm]
    congr 1; funext z; ring
  · exact ((hw.comp measurable_fst).mul ((hb.comp measurable_snd).mul hG)).aemeasurable

open Classical in
theorem wmb_inner (b : ℝ → ℝ≥0∞) (s z : ℝ) :
    ∫⁻ v in Set.Icc s z, b v = ∫⁻ v, b v * (if s ≤ v ∧ v ≤ z then 1 else 0) := by
  rw [← lintegral_indicator measurableSet_Icc]
  congr 1; funext v
  simp only [Set.indicator_apply, Set.mem_Icc]
  split_ifs <;> simp

open Classical in
theorem wmb_Bh {b : ℝ → ℝ≥0∞} (hb : Measurable b) (τ z : ℝ) :
    ∫⁻ s in Set.Icc (z - τ) z, ∫⁻ v in Set.Icc s z, b v =
      ∫⁻ v, b v * (ENNReal.ofReal (v - z + τ) * (if v ≤ z then 1 else 0)) := by
  have e1 : ∀ s, ∫⁻ v in Set.Icc s z, b v = 1 * ∫⁻ v, b v * (if s ≤ v ∧ v ≤ z then 1 else 0) := by
    intro s; rw [one_mul, wmb_inner]
  simp_rw [e1]
  have hG : Measurable (Function.uncurry
      (fun s v : ℝ => if s ≤ v ∧ v ≤ z then (1 : ℝ≥0∞) else 0)) := by
    show Measurable (fun p : ℝ × ℝ => if p.1 ≤ p.2 ∧ p.2 ≤ z then (1 : ℝ≥0∞) else 0)
    exact Measurable.ite ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) measurable_const measurable_const
  rw [wmb_swap hb measurable_const hG]
  congr 1; funext v
  congr 1
  by_cases hvz : v ≤ z
  · simp only [hvz, and_true, if_true, mul_one, one_mul]
    have : (fun s : ℝ => if s ≤ v then (1 : ℝ≥0∞) else 0) = (Set.Iic v).indicator 1 := by
      funext s; simp [Set.indicator_apply]
    rw [this, lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    have : Set.Iic v ∩ Set.Icc (z - τ) z = Set.Icc (z - τ) v := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hvz⟩
    rw [this, Real.volume_Icc]; congr 1; ring
  · simp [hvz]

open Classical in
theorem wmb_tele {b : ℝ → ℝ≥0∞} (hb : Measurable b) (γ τ T : ℝ) (hγ : 0 ≤ γ) (hτ : 0 < τ) :
    ∫⁻ z in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * z)) * ∫⁻ s in Set.Icc (z - τ) z, b s ≤
      ENNReal.ofReal τ * (∫⁻ z in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * z)) * b z)
      + (∫⁻ s in Set.Icc ((0 : ℝ) - τ) 0, ∫⁻ v in Set.Icc s (0 : ℝ), b v)
      + ENNReal.ofReal γ * ∫⁻ z in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * z)) *
          ∫⁻ s in Set.Icc (z - τ) z, ∫⁻ v in Set.Icc s z, b v := by
  have hw : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (γ * z))) := by fun_prop
  have e1 : ∀ z : ℝ, ∫⁻ s in Set.Icc (z - τ) z, b s =
      ∫⁻ s, b s * (if z - τ ≤ s ∧ s ≤ z then 1 else 0) := fun z => wmb_inner b _ _
  simp_rw [e1, wmb_Bh hb τ]
  have hG1 : Measurable (Function.uncurry
      (fun z s : ℝ => if z - τ ≤ s ∧ s ≤ z then (1 : ℝ≥0∞) else 0)) := by
    show Measurable (fun p : ℝ × ℝ => if p.1 - τ ≤ p.2 ∧ p.2 ≤ p.1 then (1 : ℝ≥0∞) else 0)
    exact Measurable.ite ((measurableSet_le (measurable_fst.sub_const _) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)) measurable_const measurable_const
  have hG2 : Measurable (Function.uncurry
      (fun z v : ℝ => ENNReal.ofReal (v - z + τ) * (if v ≤ z then (1 : ℝ≥0∞) else 0))) := by
    show Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.2 - p.1 + τ) * (if p.2 ≤ p.1 then (1 : ℝ≥0∞) else 0))
    refine Measurable.mul (by fun_prop) ?_
    exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
      measurable_const
  rw [wmb_swap hb hw hG1, wmb_swap hb hw hG2]
  have e3 : ∫⁻ z in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * z)) * b z =
      ∫⁻ v, b v * (ENNReal.ofReal (Real.exp (γ * v)) * (Set.Icc 0 T).indicator 1 v) := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; funext v
    simp only [Set.indicator_apply]
    split_ifs <;> simp [mul_comm]
  rw [e3]
  have hK2m : Measurable (fun s : ℝ => b s * ∫⁻ z in Set.Icc 0 T,
      ENNReal.ofReal (Real.exp (γ * z)) *
        (ENNReal.ofReal (s - z + τ) * (if s ≤ z then (1 : ℝ≥0∞) else 0))) := by
    have : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (γ * p.1)) *
        (ENNReal.ofReal (p.2 - p.1 + τ) * (if p.2 ≤ p.1 then (1 : ℝ≥0∞) else 0))) :=
      (hw.comp measurable_fst).mul hG2
    exact hb.mul this.lintegral_prod_left'
  have hk1m : Measurable (fun v : ℝ => b v * (ENNReal.ofReal (Real.exp (γ * v)) *
      (Set.Icc 0 T).indicator 1 v)) :=
    hb.mul (hw.mul (measurable_one.indicator measurableSet_Icc))
  have hk2m : Measurable (fun v : ℝ => b v * (ENNReal.ofReal (v - 0 + τ) *
      (if v ≤ 0 then (1 : ℝ≥0∞) else 0))) :=
    hb.mul (hG2.comp (measurable_const.prodMk measurable_id))
  rw [← lintegral_const_mul _ hk1m, ← lintegral_const_mul _ hK2m,
    ← lintegral_add_left (hk1m.const_mul _),
    ← lintegral_add_left (f := fun a => ENNReal.ofReal τ * (b a * (ENNReal.ofReal (Real.exp (γ * a)) *
      (Set.Icc 0 T).indicator 1 a)) + b a * (ENNReal.ofReal (a - 0 + τ) *
        (if a ≤ 0 then (1 : ℝ≥0∞) else 0))) ((hk1m.const_mul _).add hk2m)]
  refine lintegral_mono fun v => ?_
  have hk := wmb_kernel γ τ T v hγ hτ
  rw [sub_zero]
  refine (mul_le_mul_of_nonneg_left hk zero_le).trans (le_of_eq ?_)
  ring

theorem wmb_Bh_le (b : ℝ → ℝ≥0∞) (τ z : ℝ) (hτ : 0 ≤ τ) :
    ∫⁻ s in Set.Icc (z - τ) z, ∫⁻ v in Set.Icc s z, b v ≤
      ENNReal.ofReal τ * ∫⁻ s in Set.Icc (z - τ) z, b s := by
  calc _ ≤ ∫⁻ _s in Set.Icc (z - τ) z, ∫⁻ v in Set.Icc (z - τ) z, b v :=
        setLIntegral_mono' measurableSet_Icc fun s hs =>
          lintegral_mono_set (Set.Icc_subset_Icc_left hs.1)
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, mul_comm]; congr 2; ring

open Classical in
theorem wmb_F {a : ℝ → ℝ≥0∞} (ha : Measurable a) (γ τ T : ℝ) (hγ : 0 ≤ γ) (hτ : 0 < τ) :
    ∫⁻ z in Set.Icc (2 * τ) T, ENNReal.ofReal (Real.exp (γ * z)) *
        ∫⁻ y in Set.Icc (z - 2 * τ) z, a y ≤
      ENNReal.ofReal (2 * τ * Real.exp (2 * τ * γ)) *
        ∫⁻ y in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * y)) * a y := by
  have hw : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (γ * z))) := by fun_prop
  simp_rw [wmb_inner a]
  have hG : Measurable (Function.uncurry
      (fun z y : ℝ => if z - 2 * τ ≤ y ∧ y ≤ z then (1 : ℝ≥0∞) else 0)) := by
    show Measurable (fun p : ℝ × ℝ => if p.1 - 2 * τ ≤ p.2 ∧ p.2 ≤ p.1 then (1 : ℝ≥0∞) else 0)
    exact Measurable.ite ((measurableSet_le (measurable_fst.sub_const _) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)) measurable_const measurable_const
  rw [wmb_swap ha hw hG]
  have e3 : ∫⁻ y in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * y)) * a y =
      ∫⁻ y, a y * (ENNReal.ofReal (Real.exp (γ * y)) * (Set.Icc 0 T).indicator 1 y) := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; funext v
    simp only [Set.indicator_apply]
    split_ifs <;> simp [mul_comm]
  rw [e3, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hy : y ∈ Set.Icc 0 T
  · rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
    calc _ ≤ ∫⁻ z in Set.Icc (2 * τ) T, (Set.Icc y (y + 2 * τ)).indicator
          (fun _ => ENNReal.ofReal (Real.exp (γ * (y + 2 * τ)))) z := by
          refine setLIntegral_mono' measurableSet_Icc fun z hz => ?_
          split_ifs with h
          · rw [Set.indicator_of_mem (show z ∈ Set.Icc y (y + 2 * τ) from ⟨h.2, by linarith [h.1]⟩),
              mul_one]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [h.1]))
          · simp
      _ ≤ ∫⁻ z, (Set.Icc y (y + 2 * τ)).indicator
          (fun _ => ENNReal.ofReal (Real.exp (γ * (y + 2 * τ)))) z := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Real.exp (γ * (y + 2 * τ))) * ENNReal.ofReal (2 * τ) := by
          rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]; congr 2; ring
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show γ * (y + 2 * τ) = 2 * τ * γ + γ * y by ring, Real.exp_add]; ring
  · rw [Set.indicator_of_notMem hy, mul_zero]
    calc _ ≤ ∫⁻ _z in Set.Icc (2 * τ) T, (0 : ℝ≥0∞) := by
          refine setLIntegral_mono' measurableSet_Icc fun z hz => ?_
          split_ifs with h
          · exfalso; exact hy ⟨by linarith [h.1, hz.1], h.2.trans hz.2⟩
          · simp
      _ = 0 := by simp
      _ ≤ _ := zero_le

theorem wmb_pt {θ τ k κ : ℝ} (hθ : 0 ≤ θ) (hτ : 0 ≤ τ) (hk : 0 ≤ k) (hκ : 0 ≤ κ)
    (hτκ : τ * κ ≤ 1 / 4) (E A I : ℝ≥0∞) (hE : E ≤ 2 * I) :
    ENNReal.ofReal (θ / 4) * E + ENNReal.ofReal (θ * τ) * (ENNReal.ofReal k * A + ENNReal.ofReal κ * E)
      ≤ ENNReal.ofReal (θ * τ * k) * A + ENNReal.ofReal θ * I := by
  have h1 : ENNReal.ofReal (θ / 4) * E + ENNReal.ofReal (θ * τ) * (ENNReal.ofReal k * A + ENNReal.ofReal κ * E)
      = ENNReal.ofReal (θ * τ * k) * A + ENNReal.ofReal (θ / 4 + θ * τ * κ) * E := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ θ * τ),
      ENNReal.ofReal_mul (by positivity : 0 ≤ θ * τ)]
    ring
  rw [h1]
  refine add_le_add le_rfl ?_
  calc ENNReal.ofReal (θ / 4 + θ * τ * κ) * E ≤ ENNReal.ofReal (θ / 4 + θ * τ * κ) * (2 * I) := by gcongr
    _ = ENNReal.ofReal (2 * (θ / 4 + θ * τ * κ)) * I := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
    _ ≤ _ := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left hτκ hθ]

theorem wmb_wfin {f : ℝ → ℝ≥0∞} {γ τ T : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ)
    (hf : ∫⁻ v in Set.Icc (-τ) T, f v < ⊤) :
    ∫⁻ v in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * v)) * f v ≠ ⊤ := by
  refine (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := Real.exp (γ * T))) hf)).ne
  calc _ ≤ ∫⁻ v in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * T)) * f v :=
        setLIntegral_mono' measurableSet_Icc fun v hv =>
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hv.2 hγ))) zero_le
    _ = ENNReal.ofReal (Real.exp (γ * T)) * ∫⁻ v in Set.Icc 0 T, f v :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_of_nonneg_left (lintegral_mono_set (Set.Icc_subset_Icc (neg_nonpos.2 hτ) le_rfl)) zero_le

theorem wmb_assemble {a e : ℝ → ℝ≥0∞} (ham : Measurable a) (hem : Measurable e)
    {τ γ c₁ c₂ lam₂ θ k κ H : ℝ} {U0 : ℝ≥0∞} (hU0 : U0 ≠ ⊤)
    (hτ : 0 < τ) (hγ : 0 ≤ γ) (hc₂ : 0 ≤ c₂) (hθ : 0 ≤ θ) (hk : 0 ≤ k) (hκ : 0 ≤ κ)
    (hτκ : τ * κ ≤ 1 / 4) (hH : 0 ≤ H)
    (hroot : 2 * τ * γ * Real.exp (2 * τ * γ) * H + γ * c₂ = lam₂ - θ * τ * k)
    (hD : ∀ T : ℝ≥0, ENNReal.ofReal (c₁ * Real.exp (γ * T)) * a T +
        ENNReal.ofReal lam₂ * ∫⁻ v in Set.Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (γ * v)) * a v ≤
      U0 + ∫⁻ v in Set.Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (γ * v)) *
        (ENNReal.ofReal (γ * c₂) * a v + ENNReal.ofReal (θ / 4) * e v))
    (hS : ∀ z : ℝ, 0 ≤ z → e z ≤ 2 * ∫⁻ s in Set.Icc (z - τ) z,
        (ENNReal.ofReal k * a s + ENNReal.ofReal κ * e s))
    (hV : ∀ z : ℝ, 2 * τ ≤ z → ENNReal.ofReal θ * ∫⁻ s in Set.Icc (z - τ) z, ∫⁻ v in Set.Icc s z,
        (ENNReal.ofReal k * a v + ENNReal.ofReal κ * e v) ≤
      ENNReal.ofReal H * ∫⁻ y in Set.Icc (z - 2 * τ) z, a y)
    (hla : ∀ T : ℝ, ∫⁻ v in Set.Icc (-τ) T, a v < ⊤)
    (hle : ∀ T : ℝ, ∫⁻ v in Set.Icc (-τ) T, e v < ⊤) :
    ∃ C : ℝ, ∀ t : ℝ≥0, 2 * τ ≤ (t : ℝ) →
      ENNReal.ofReal (c₁ * Real.exp (γ * t)) * a t ≤ ENNReal.ofReal C := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ≥0∞, b = fun v => ENNReal.ofReal k * a v + ENNReal.ofReal κ * e v :=
    ⟨_, rfl⟩
  have hbz : ∀ v, b v = ENNReal.ofReal k * a v + ENNReal.ofReal κ * e v := fun v => by rw [hb]
  have hS' : ∀ z : ℝ, 0 ≤ z → e z ≤ 2 * ∫⁻ s in Set.Icc (z - τ) z, b s := by
    simp only [hbz]; exact hS
  have hV' : ∀ z : ℝ, 2 * τ ≤ z → ENNReal.ofReal θ * ∫⁻ s in Set.Icc (z - τ) z,
      ∫⁻ v in Set.Icc s z, b v ≤ ENNReal.ofReal H * ∫⁻ y in Set.Icc (z - 2 * τ) z, a y := by
    simp only [hbz]; exact hV
  have hbm : Measurable b := by rw [hb]; exact (ham.const_mul _).add (hem.const_mul _)
  have hw : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (γ * z))) := by fun_prop
  have hbfin : ∀ T : ℝ, ∫⁻ v in Set.Icc (-τ) T, b v < ⊤ := by
    intro T
    simp only [hbz]
    rw [lintegral_add_left (ham.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hla T),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hle T)⟩
  have hB0 : ∫⁻ s in Set.Icc ((0 : ℝ) - τ) 0, ∫⁻ v in Set.Icc s (0 : ℝ), b v < ⊤ :=
    (wmb_Bh_le b τ 0 hτ.le).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [zero_sub]; exact hbfin 0))
  have hJ0 : ∫⁻ z in Set.Icc 0 (2 * τ), ENNReal.ofReal (Real.exp (γ * z)) *
      ∫⁻ s in Set.Icc (z - τ) z, ∫⁻ v in Set.Icc s z, b v < ⊤ := by
    calc _ ≤ ∫⁻ z in Set.Icc 0 (2 * τ), ENNReal.ofReal (Real.exp (γ * (2 * τ))) *
          (ENNReal.ofReal τ * ∫⁻ s in Set.Icc (-τ) (2 * τ), b s) :=
          setLIntegral_mono' measurableSet_Icc fun z hz => by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [hz.2])))
              ((wmb_Bh_le b τ z hτ.le).trans ?_)
            exact mul_le_mul_of_nonneg_left
              (lintegral_mono_set (Set.Icc_subset_Icc (by linarith [hz.1]) hz.2)) zero_le
      _ < ⊤ := by
          rw [setLIntegral_const, Real.volume_Icc]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hbfin _))) ENNReal.ofReal_lt_top
  set B0 := ∫⁻ s in Set.Icc ((0 : ℝ) - τ) 0, ∫⁻ v in Set.Icc s (0 : ℝ), b v with hB0def
  set J0 := ∫⁻ z in Set.Icc 0 (2 * τ), ENNReal.ofReal (Real.exp (γ * z)) *
      ∫⁻ s in Set.Icc (z - τ) z, ∫⁻ v in Set.Icc s z, b v with hJ0def
  set C₀ := U0 + ENNReal.ofReal θ * B0 + ENNReal.ofReal θ * (ENNReal.ofReal γ * J0) with hC₀def
  have hC₀ : C₀ ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hU0, ?_⟩, ?_⟩
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB0.ne
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ0.ne)
  refine ⟨C₀.toReal, fun t ht => ?_⟩
  rw [ENNReal.ofReal_toReal hC₀]
  set T : ℝ := (t : ℝ) with hT
  have hT0 : 0 ≤ T := t.2
  set A := ∫⁻ v in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * v)) * a v with hA
  set Ee := ∫⁻ v in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * v)) * e v with hEe
  set Wb := ∫⁻ v in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * v)) * b v with hWb
  set J1 := ∫⁻ z in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * z)) *
      ∫⁻ s in Set.Icc (z - τ) z, b s with hJ1
  set J := ∫⁻ z in Set.Icc 0 T, ENNReal.ofReal (Real.exp (γ * z)) *
      ∫⁻ s in Set.Icc (z - τ) z, ∫⁻ v in Set.Icc s z, b v with hJ
  set J2 := ∫⁻ z in Set.Icc (2 * τ) T, ENNReal.ofReal (Real.exp (γ * z)) *
      ∫⁻ s in Set.Icc (z - τ) z, ∫⁻ v in Set.Icc s z, b v with hJ2
  have hAfin : A ≠ ⊤ := wmb_wfin hγ hτ.le (hla T)
  have hWbfin : Wb ≠ ⊤ := wmb_wfin hγ hτ.le (hbfin T)
  have S2 : ENNReal.ofReal (θ / 4) * Ee + ENNReal.ofReal (θ * τ) * Wb ≤
      ENNReal.ofReal (θ * τ * k) * A + ENNReal.ofReal θ * J1 := by
    calc _ = ∫⁻ z in Set.Icc 0 T, (ENNReal.ofReal (θ / 4) * (ENNReal.ofReal (Real.exp (γ * z)) * e z)
          + ENNReal.ofReal (θ * τ) * (ENNReal.ofReal (Real.exp (γ * z)) * b z)) := by
          have hm1 : Measurable (fun z => ENNReal.ofReal (θ / 4) *
              (ENNReal.ofReal (Real.exp (γ * z)) * e z)) := (hw.mul hem).const_mul _
          rw [lintegral_add_left hm1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ z in Set.Icc 0 T, (ENNReal.ofReal (θ * τ * k) * (ENNReal.ofReal (Real.exp (γ * z)) * a z)
          + ENNReal.ofReal θ * (ENNReal.ofReal (Real.exp (γ * z)) *
            ∫⁻ s in Set.Icc (z - τ) z, b s)) :=
          setLIntegral_mono' measurableSet_Icc fun z hz => by
            have h := wmb_pt hθ hτ.le hk hκ hτκ (e z) (a z) _ (hS' z hz.1)
            rw [← hbz] at h
            calc _ = ENNReal.ofReal (Real.exp (γ * z)) *
                  (ENNReal.ofReal (θ / 4) * e z + ENNReal.ofReal (θ * τ) * b z) := by ring
              _ ≤ ENNReal.ofReal (Real.exp (γ * z)) * (ENNReal.ofReal (θ * τ * k) * a z +
                  ENNReal.ofReal θ * ∫⁻ s in Set.Icc (z - τ) z, b s) := by gcongr
              _ = _ := by ring
      _ = _ := by
          have hm1 : Measurable (fun z => ENNReal.ofReal (θ * τ * k) *
              (ENNReal.ofReal (Real.exp (γ * z)) * a z)) := (hw.mul ham).const_mul _
          rw [lintegral_add_left hm1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have S3 := wmb_tele hbm γ τ T hγ hτ
  have h4 : ENNReal.ofReal (θ / 4) * Ee + ENNReal.ofReal (θ * τ) * Wb ≤
      (ENNReal.ofReal (θ * τ * k) * A + ENNReal.ofReal θ * B0 + ENNReal.ofReal θ * (ENNReal.ofReal γ * J))
        + ENNReal.ofReal (θ * τ) * Wb := by
    calc _ ≤ _ := S2
      _ ≤ ENNReal.ofReal (θ * τ * k) * A + ENNReal.ofReal θ * (ENNReal.ofReal τ * Wb + B0 +
          ENNReal.ofReal γ * J) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul hθ]; ring
  have S1 := ENNReal.le_of_add_le_add_right
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWbfin) h4
  have hJsplit : J ≤ J0 + J2 := by
    calc J ≤ ∫⁻ z in Set.Icc 0 (2 * τ) ∪ Set.Icc (2 * τ) T, ENNReal.ofReal (Real.exp (γ * z)) *
          ∫⁻ s in Set.Icc (z - τ) z, ∫⁻ v in Set.Icc s z, b v := by
          apply lintegral_mono_set
          intro z hz
          rcases le_total z (2 * τ) with h | h
          · exact Or.inl ⟨hz.1, h⟩
          · exact Or.inr ⟨h, hz.2⟩
      _ ≤ J0 + J2 := lintegral_union_le _ _ _
  have hJ2b : ENNReal.ofReal θ * J2 ≤
      ENNReal.ofReal H * (ENNReal.ofReal (2 * τ * Real.exp (2 * τ * γ)) * A) := by
    calc ENNReal.ofReal θ * J2 = ∫⁻ z in Set.Icc (2 * τ) T, ENNReal.ofReal (Real.exp (γ * z)) *
          (ENNReal.ofReal θ * ∫⁻ s in Set.Icc (z - τ) z, ∫⁻ v in Set.Icc s z, b v) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1; funext z; ring
      _ ≤ ∫⁻ z in Set.Icc (2 * τ) T, ENNReal.ofReal (Real.exp (γ * z)) *
          (ENNReal.ofReal H * ∫⁻ y in Set.Icc (z - 2 * τ) z, a y) :=
          setLIntegral_mono' measurableSet_Icc fun z hz =>
            mul_le_mul_of_nonneg_left (hV' z hz.1) zero_le
      _ = ENNReal.ofReal H * ∫⁻ z in Set.Icc (2 * τ) T, ENNReal.ofReal (Real.exp (γ * z)) *
          ∫⁻ y in Set.Icc (z - 2 * τ) z, a y := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1; funext z; ring
      _ ≤ _ := by gcongr; exact wmb_F ham γ τ T hγ hτ
  have hDt := hD t
  have hsplitD : ∫⁻ v in Set.Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (γ * v)) *
      (ENNReal.ofReal (γ * c₂) * a v + ENNReal.ofReal (θ / 4) * e v) =
      ENNReal.ofReal (γ * c₂) * A + ENNReal.ofReal (θ / 4) * Ee := by
    have hm1 : Measurable (fun v => ENNReal.ofReal (γ * c₂) *
        (ENNReal.ofReal (Real.exp (γ * v)) * a v)) := (hw.mul ham).const_mul _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left hm1]
    congr 1; funext v; ring
  rw [hsplitD] at hDt
  have hl : lam₂ = γ * c₂ + θ * τ * k + γ * (H * (2 * τ * Real.exp (2 * τ * γ))) := by
    linear_combination (-1 : ℝ) * hroot
  have hfinal : ENNReal.ofReal (c₁ * Real.exp (γ * T)) * a T + ENNReal.ofReal lam₂ * A ≤
      C₀ + ENNReal.ofReal lam₂ * A := by
    calc _ ≤ _ := hDt
      _ ≤ U0 + (ENNReal.ofReal (γ * c₂) * A + (ENNReal.ofReal (θ * τ * k) * A +
          ENNReal.ofReal θ * B0 + ENNReal.ofReal θ * (ENNReal.ofReal γ * (J0 + J2)))) := by
          gcongr
          exact S1.trans (by gcongr)
      _ = C₀ + (ENNReal.ofReal (γ * c₂) * A + ENNReal.ofReal (θ * τ * k) * A +
          ENNReal.ofReal γ * (ENNReal.ofReal θ * J2)) := by rw [hC₀def]; ring
      _ ≤ C₀ + (ENNReal.ofReal (γ * c₂) * A + ENNReal.ofReal (θ * τ * k) * A +
          ENNReal.ofReal γ * (ENNReal.ofReal H * (ENNReal.ofReal (2 * τ * Real.exp (2 * τ * γ)) * A))) := by
          gcongr
      _ = C₀ + ENNReal.ofReal lam₂ * A := by
          rw [hl, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul hγ, ENNReal.ofReal_mul hγ, ENNReal.ofReal_mul hH]
          ring
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin) hfinal

end You2015.Expo.WMB

namespace You2015.Expo.WMB

theorem wmb_meas_x {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {𝓕 : Filtration ℝ≥0 mΩ}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsStronglyProgressive 𝓕 x) : Measurable (fun z : ℝ≥0 × Ω => x z.1 z.2) := by
  have hk : ∀ k : ℕ, Measurable (fun z : ℝ≥0 × Ω => x (min z.1 k) z.2) := by
    intro k
    have h1 := (hx (k : ℝ≥0)).measurable
    have h2 : Measurable[Subtype.instMeasurableSpace.prod mΩ]
        (fun p : Set.Iic (k : ℝ≥0) × Ω => x p.1 p.2) :=
      h1.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (𝓕.le _))) le_rfl
    have h3 : Measurable (fun z : ℝ≥0 × Ω =>
        ((⟨min z.1 k, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic (k : ℝ≥0)), z.2)) :=
      ((measurable_fst.min measurable_const).subtype_mk).prodMk measurable_snd
    exact h2.comp h3
  refine measurable_of_tendsto_metrizable hk ?_
  rw [tendsto_pi_nhds]
  intro z
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈z.1⌉₊] with k hk
  have : z.1 ≤ (k : ℝ≥0) := (Nat.le_ceil z.1).trans (by exact_mod_cast hk)
  simp [min_eq_left this]

theorem wmb_meas_delta (τ : ℝ≥0) : Measurable (You2015.Shared.delta τ) := by
  unfold You2015.Shared.delta
  exact ((measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0))).comp
    (measurable_id.div_const τ).nat_floor).mul_const τ

theorem wmb_delta_gt {τ : ℝ≥0} (hτ : 0 < τ) (t : ℝ≥0) :
    (t : ℝ) < You2015.Shared.delta τ t + τ := by
  unfold You2015.Shared.delta
  have h1 : t / τ < (⌊t / τ⌋₊ : ℝ≥0) + 1 := by exact_mod_cast Nat.lt_floor_add_one (t / τ)
  have h2 : t < ((⌊t / τ⌋₊ : ℝ≥0) + 1) * τ := (div_lt_iff₀ hτ).1 h1
  have h3 : (t : ℝ) < (((⌊t / τ⌋₊ : ℝ≥0) + 1) * τ : ℝ≥0) := by exact_mod_cast h2
  push_cast at h3 ⊢
  linarith

theorem wmb_sq_add (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  rw [← NNReal.coe_le_coe]; push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]

theorem wmb_enorm_sq {E : Type*} [NormedAddCommGroup E] (v : E) :
    ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem wmb_maj {E : Type*} [NormedAddCommGroup E] {m : ℕ} (τ : ℝ≥0) (K₁ K₂ K₃ : ℝ)
    (X Y F V : E) (G : Fin m → E) (hF : ‖F‖ ≤ K₁ * ‖X‖) (hV : ‖V‖ ≤ K₃ * ‖Y‖)
    (hG : ∑ k, ‖G k‖ ^ 2 ≤ K₂ ^ 2 * ‖X‖ ^ 2) (hK1 : 0 ≤ K₁) (hK3 : 0 ≤ K₃) :
    (τ : ℝ≥0∞) * ‖F + V‖ₑ ^ 2 + ∑ k, ‖G k‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) * ‖X‖ₑ ^ 2
        + ENNReal.ofReal (4 * τ * K₃ ^ 2) * ‖X - Y‖ₑ ^ 2 := by
  have hτ : (0 : ℝ) ≤ τ := τ.2
  have hreal : (τ : ℝ) * ‖F + V‖ ^ 2 + ∑ k, ‖G k‖ ^ 2 ≤
      (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) * ‖X‖ ^ 2 + 4 * τ * K₃ ^ 2 * ‖X - Y‖ ^ 2 := by
    have h1 : ‖F + V‖ ≤ K₁ * ‖X‖ + K₃ * ‖Y‖ := (norm_add_le _ _).trans (add_le_add hF hV)
    have hY : ‖Y‖ ≤ ‖X‖ + ‖X - Y‖ := by
      have := norm_sub_le X (X - Y); simp only [sub_sub_cancel] at this; linarith
    have h2 : ‖F + V‖ ^ 2 ≤ 2 * K₁ ^ 2 * ‖X‖ ^ 2 + 2 * K₃ ^ 2 * ‖Y‖ ^ 2 := by
      have h0 : 0 ≤ ‖F + V‖ := norm_nonneg _
      nlinarith [sq_nonneg (K₁ * ‖X‖ - K₃ * ‖Y‖), mul_le_mul h1 h1 h0 (by positivity)]
    have h3 : ‖Y‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 + 2 * ‖X - Y‖ ^ 2 := by
      have h0 : 0 ≤ ‖Y‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖X‖ - ‖X - Y‖), mul_le_mul hY hY h0 (by positivity)]
    have h4 : ‖F + V‖ ^ 2 ≤ (2 * K₁ ^ 2 + 4 * K₃ ^ 2) * ‖X‖ ^ 2 + 4 * K₃ ^ 2 * ‖X - Y‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * K₃ ^ 2)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hτ]
  simp only [wmb_enorm_sq]
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hτ,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

end You2015.Expo.WMB

open You2015.Expo You2015.Expo.WMB You2015.Shared

theorem solution
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (hU : C21 U Ut Ux Uxx) (lam₁ lam₂ : ℝ) (h31 : Assumption31 Γ f u g U Ut Ux Uxx lam₁ lam₂)
    (c₁ c₂ : ℝ) (h41 : Assumption41 U c₁ c₂)
    (τ : ℝ≥0) (h35 : Condition35 K₁ K₂ K₃ lam₁ lam₂ τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x) :
    ∀ γ : ℝ, 0 < γ → rateEquationLHS K₁ K₂ K₃ lam₁ c₂ τ γ = lam K₁ K₂ K₃ lam₁ lam₂ τ →
      ∃ C : ℝ, ∀ t : ℝ≥0, 2 * τ ≤ t →
        ENNReal.ofReal (c₁ * Real.exp (γ * t)) * ∫⁻ ω, ‖x t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C := by
  intro γ hγ hroot
  have hl1 : 0 < lam₁ := h31.1
  have hc1 : 0 < c₁ := h41.1
  have hc2 : 0 < c₂ := h41.2.1
  have hK1 : 0 < K₁ := h21.1
  have hK3 : 0 < K₃ := h22.1
  have hτ0 : 0 < τ := h35.1
  have hτ : (0 : ℝ) < τ := by exact_mod_cast h35.1
  have hτK : (τ : ℝ) * K₃ ≤ 1 / 4 := by
    have h := h35.2.2
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hden : 0 < 1 - 6 * (τ : ℝ) ^ 2 * K₃ ^ 2 := by
    have : ((τ : ℝ) * K₃) ^ 2 ≤ 1 / 16 := by
      have h0 : 0 ≤ (τ : ℝ) * K₃ := by positivity
      nlinarith
    nlinarith
  have hth : 0 < theta K₃ lam₁ := by unfold theta; positivity
  have hH : 0 ≤ H1 K₁ K₂ K₃ lam₁ τ + τ * H2 K₁ K₂ K₃ lam₁ τ := by
    unfold H1 H2
    have := hth.le
    positivity
  have hxm := wmb_meas_x hx.1
  have hδm := wmb_meas_delta τ
  have hF1 : Measurable (fun p : ℝ × Ω => ‖x p.1.toNNReal p.2‖ₑ ^ 2) :=
    ((hxm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).enorm).pow_const 2
  have hF2 : Measurable (fun p : ℝ × Ω =>
      ‖x p.1.toNNReal p.2 - x (delta τ p.1.toNNReal) p.2‖ₑ ^ 2) := by
    have h1 := hxm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
    have h2 := hxm.comp (((hδm.comp measurable_real_toNNReal).comp measurable_fst).prodMk measurable_snd)
    exact ((h1.sub h2).enorm).pow_const 2
  have ham : Measurable (fun v : ℝ => ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P) := hF1.lintegral_prod_right'
  have hem : Measurable (fun v : ℝ => ∫⁻ ω,
      ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P) := hF2.lintegral_prod_right'
  have hτκ : (τ : ℝ) * (4 * τ * K₃ ^ 2) ≤ 1 / 4 := by
    have h0 : 0 ≤ (τ : ℝ) * K₃ := by positivity
    nlinarith
  have hθ4 : K₃ ^ 2 / (4 * lam₁) = theta K₃ lam₁ / 4 := by unfold theta; ring
  have hD : ∀ T : ℝ≥0, ENNReal.ofReal (c₁ * Real.exp (γ * T)) *
        (∫⁻ ω, ‖x (T : ℝ).toNNReal ω‖ₑ ^ 2 ∂P) +
        ENNReal.ofReal lam₂ * ∫⁻ v in Set.Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (γ * v)) *
          (∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P) ≤
      ENNReal.ofReal (U x₀ r₀ 0) + ∫⁻ v in Set.Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (γ * v)) *
        (ENNReal.ofReal (γ * c₂) * (∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P) +
          ENNReal.ofReal (theta K₃ lam₁ / 4) *
            (∫⁻ ω, ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P)) := by
    intro T
    have wd := weighted_dynkin Γ hΓ f u g K₁ K₂ K₃ h21 h22 U Ut Ux Uxx hU lam₁ lam₂ h31
      c₁ c₂ h41 τ h35.1 x₀ r₀ P S x hx γ hγ.le T
    rw [hθ4] at wd
    refine le_trans (add_le_add_left ?_ _) wd
    rw [Real.toNNReal_coe, ENNReal.ofReal_mul hc1.le, mul_comm (ENNReal.ofReal c₁), mul_assoc,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr with ω
    rw [wmb_enorm_sq, ← ENNReal.ofReal_mul hc1.le]
    exact ENNReal.ofReal_le_ofReal (h41.2.2 _ _ _).1
  have hS : ∀ z : ℝ, 0 ≤ z → (∫⁻ ω, ‖x z.toNNReal ω - x (delta τ z.toNNReal) ω‖ₑ ^ 2 ∂P) ≤
      2 * ∫⁻ s in Set.Icc (z - τ) z,
        (ENNReal.ofReal (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) * (∫⁻ ω, ‖x s.toNNReal ω‖ₑ ^ 2 ∂P)
          + ENNReal.ofReal (4 * τ * K₃ ^ 2) *
            (∫⁻ ω, ‖x s.toNNReal ω - x (delta τ s.toNNReal) ω‖ₑ ^ 2 ∂P)) := by
    intro z hz
    have seb := You2015.Expo.sampling_error_bound Γ hΓ f u g K₁ K₂ K₃ h21 h22 τ h35.1 x₀ r₀ P S x hx
      z.toNNReal
    refine seb.trans ?_
    gcongr 2 * ?_
    have hmaj : ∀ ω (s : ℝ),
        (τ : ℝ≥0∞) * ‖f (x s.toNNReal ω) (S.r s.toNNReal ω) s.toNNReal +
            u (x (delta τ s.toNNReal) ω) (S.r s.toNNReal ω) s.toNNReal‖ₑ ^ 2
          + ∑ k, ‖g (x s.toNNReal ω) (S.r s.toNNReal ω) s.toNNReal k‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) * ‖x s.toNNReal ω‖ₑ ^ 2
          + ENNReal.ofReal (4 * τ * K₃ ^ 2) * ‖x s.toNNReal ω - x (delta τ s.toNNReal) ω‖ₑ ^ 2 := by
      intro ω s
      have hfg := h21.2.2.2 (x s.toNNReal ω) (S.r s.toNNReal ω) s.toNNReal
      have hu := h22.2.1 (x (delta τ s.toNNReal) ω) 0 (S.r s.toNNReal ω) s.toNNReal
      rw [h22.2.2, sub_zero, sub_zero] at hu
      exact wmb_maj τ K₁ K₂ K₃ _ _ _ _ _ hfg.1 hu hfg.2 hK1.le hK3.le
    calc _ ≤ ∫⁻ ω, ∫⁻ s in Set.Icc (delta τ z.toNNReal : ℝ) (z.toNNReal : ℝ),
          (ENNReal.ofReal (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) * ‖x s.toNNReal ω‖ₑ ^ 2
          + ENNReal.ofReal (4 * τ * K₃ ^ 2) * ‖x s.toNNReal ω - x (delta τ s.toNNReal) ω‖ₑ ^ 2) ∂volume ∂P :=
          lintegral_mono fun ω => lintegral_mono fun s => hmaj ω s
      _ = ∫⁻ s in Set.Icc (delta τ z.toNNReal : ℝ) (z.toNNReal : ℝ), ∫⁻ ω,
          (ENNReal.ofReal (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) * ‖x s.toNNReal ω‖ₑ ^ 2
          + ENNReal.ofReal (4 * τ * K₃ ^ 2) * ‖x s.toNNReal ω - x (delta τ s.toNNReal) ω‖ₑ ^ 2) ∂P := by
          apply lintegral_lintegral_swap
          exact (((hF1.comp measurable_swap).const_mul _).add
            ((hF2.comp measurable_swap).const_mul _)).aemeasurable
      _ = ∫⁻ s in Set.Icc (delta τ z.toNNReal : ℝ) (z.toNNReal : ℝ),
          (ENNReal.ofReal (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) * (∫⁻ ω, ‖x s.toNNReal ω‖ₑ ^ 2 ∂P)
          + ENNReal.ofReal (4 * τ * K₃ ^ 2) *
            (∫⁻ ω, ‖x s.toNNReal ω - x (delta τ s.toNNReal) ω‖ₑ ^ 2 ∂P)) := by
          congr 1; funext s
          have hm : Measurable (fun ω => ENNReal.ofReal (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) *
              ‖x s.toNNReal ω‖ₑ ^ 2) :=
            ((hF1.comp (measurable_const.prodMk measurable_id)).const_mul _)
          rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by
          apply lintegral_mono_set
          have hgt := wmb_delta_gt hτ0 z.toNNReal
          rw [Real.coe_toNNReal _ hz] at hgt ⊢
          exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hV : ∀ z : ℝ, 2 * (τ : ℝ) ≤ z → ENNReal.ofReal (theta K₃ lam₁) *
      ∫⁻ s in Set.Icc (z - τ) z, ∫⁻ v in Set.Icc s z,
        (ENNReal.ofReal (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) * (∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P)
          + ENNReal.ofReal (4 * τ * K₃ ^ 2) *
            (∫⁻ ω, ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P)) ≤
      ENNReal.ofReal (H1 K₁ K₂ K₃ lam₁ τ + τ * H2 K₁ K₂ K₃ lam₁ τ) *
        ∫⁻ y in Set.Icc (z - 2 * τ) z, (∫⁻ ω, ‖x y.toNNReal ω‖ₑ ^ 2 ∂P) := by
    intro z hz
    have hz0 : 0 ≤ z := le_trans (by positivity) hz
    have h2 : 2 * τ ≤ z.toNNReal := by
      rw [Real.le_toNNReal_iff_coe_le hz0]; push_cast; exact hz
    have := vbar_hat_bound Γ hΓ f u g K₁ K₂ K₃ h21 h22 lam₁ hl1 τ h35.1 h35.2.2 x₀ r₀ P S x hx
      z.toNNReal h2
    rw [Real.coe_toNNReal _ hz0] at this
    exact this
  have hinf := You2015.Expo.h_infinity_stability Γ hΓ f u g K₁ K₂ K₃ h21 h22 U Ut Ux Uxx hU
    lam₁ lam₂ h31 τ h35 x₀ r₀ P S x hx
  have ha0 : (∫⁻ ω, ‖x 0 ω‖ₑ ^ 2 ∂P) < ⊤ := hx.2.2.1 0
  have hla : ∀ T : ℝ, ∫⁻ v in Set.Icc (-(τ : ℝ)) T, (∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P) < ⊤ := by
    intro T
    calc _ ≤ ∫⁻ v in Set.Icc (-(τ : ℝ)) 0 ∪ Set.Ici 0, (∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P) := by
          apply lintegral_mono_set
          intro v hv
          rcases le_total v 0 with h | h
          · exact Or.inl ⟨hv.1, h⟩
          · exact Or.inr h
      _ ≤ _ := lintegral_union_le _ _ _
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨?_, hinf⟩
          calc _ = ∫⁻ v in Set.Icc (-(τ : ℝ)) 0, (∫⁻ ω, ‖x 0 ω‖ₑ ^ 2 ∂P) :=
                setLIntegral_congr_fun measurableSet_Icc fun v hv => by
                  rw [Real.toNNReal_of_nonpos hv.2]
            _ < ⊤ := by
                rw [setLIntegral_const, Real.volume_Icc]
                exact ENNReal.mul_lt_top ha0 ENNReal.ofReal_lt_top
  have hle : ∀ T : ℝ, ∫⁻ v in Set.Icc (-(τ : ℝ)) T,
      (∫⁻ ω, ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P) < ⊤ := by
    intro T
    set J := ⌊T.toNNReal / τ⌋₊
    set M := ∑ j ∈ Finset.range (J + 1), ∫⁻ ω, ‖x ((j : ℝ≥0) * τ) ω‖ₑ ^ 2 ∂P with hM
    have hMfin : M < ⊤ := ENNReal.sum_lt_top.2 fun j _ => hx.2.2.1 _
    have hpt : ∀ v ∈ Set.Icc (-(τ : ℝ)) T,
        (∫⁻ ω, ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P) ≤
          2 * (∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P) + 2 * M := by
      intro v hv
      have hm : Measurable (fun ω => 2 * ‖x v.toNNReal ω‖ₑ ^ 2) :=
        ((hxm.comp (measurable_const.prodMk measurable_id)).enorm.pow_const 2).const_mul _
      calc _ ≤ ∫⁻ ω, (2 * ‖x v.toNNReal ω‖ₑ ^ 2 + 2 * ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2) ∂P :=
            lintegral_mono fun ω => (pow_le_pow_left₀ zero_le (enorm_sub_le) 2).trans (wmb_sq_add _ _)
        _ = 2 * (∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P) + 2 * ∫⁻ ω, ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P := by
            rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by norm_num),
              lintegral_const_mul' _ _ (by norm_num)]
        _ ≤ _ := by
            gcongr
            have hj : ⌊v.toNNReal / τ⌋₊ ∈ Finset.range (J + 1) := by
              rw [Finset.mem_range, Nat.lt_succ_iff]
              apply Nat.floor_le_floor
              gcongr
              exact hv.2
            exact Finset.single_le_sum (f := fun j : ℕ => ∫⁻ ω, ‖x ((j : ℝ≥0) * τ) ω‖ₑ ^ 2 ∂P)
              (fun _ _ => zero_le) hj
    calc _ ≤ ∫⁻ v in Set.Icc (-(τ : ℝ)) T, (2 * (∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P) + 2 * M) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = 2 * (∫⁻ v in Set.Icc (-(τ : ℝ)) T, (∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P)) +
            2 * M * volume (Set.Icc (-(τ : ℝ)) T) := by
          rw [lintegral_add_left (ham.const_mul _), lintegral_const_mul' _ _ (by norm_num),
            setLIntegral_const]
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) (hla T), ?_⟩
          rw [Real.volume_Icc]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hMfin) ENNReal.ofReal_lt_top
  obtain ⟨C, hC⟩ := wmb_assemble ham hem (U0 := ENNReal.ofReal (U x₀ r₀ 0)) ENNReal.ofReal_ne_top
    hτ hγ.le hc2.le hth.le (by positivity) (by positivity) hτκ hH hroot hD hS hV hla hle
  refine ⟨C, fun t ht => ?_⟩
  have := hC t (by exact_mod_cast ht)
  rw [Real.toNNReal_coe] at this
  exact this

-- Prove2me | solution 1 for Noba2018.Periodic.generator_integrand_negative_compact_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:40:49.124268+00:00
-- url     : https://prove2.me/submissions/c6ed669b-e690-44ff-9d9b-38efffc97e0b

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
/-- Uniform compensated increment from a first-derivative bound. This is
the near-jump envelope in the bounded-variation branch. -/
private theorem first_order_taylor_bound_on_interval
    (f : ℝ → ℝ) (a b M x z : ℝ) (hx : x ∈ Icc a b) (hxz : x+z ∈ Icc a b)
    (hd : ∀ y ∈ Icc a b, DifferentiableAt ℝ f y)
    (hM : ∀ y ∈ Icc a b, ‖deriv f y‖ ≤ M) :
    ‖f (x+z)-f x-deriv f x*z‖ ≤ 2*M*‖z‖ := by
  have H := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hd hM hx hxz
  rw [add_sub_cancel_left] at H
  calc
    ‖f (x+z)-f x-deriv f x*z‖ ≤ ‖f (x+z)-f x‖+‖deriv f x*z‖ := norm_sub_le _ _
    _ ≤ M*‖z‖+M*‖z‖ := by
      rw [norm_mul]
      exact add_le_add H (mul_le_mul_of_nonneg_right (hM _ hx) (norm_nonneg _))
    _ = _ := by ring

/-- Uniform compensated increment from a second-derivative bound. This is
the quadratic near-jump envelope when the small jumps have infinite total
variation. It uses two mean-value bounds rather than a Taylor remainder
variance assumption. -/
private theorem second_order_taylor_bound_on_interval
    (f : ℝ → ℝ) (a b M x z : ℝ) (hx : x ∈ Icc a b) (hxz : x+z ∈ Icc a b)
    (hz : z ≤ 0) (hM0 : 0 ≤ M)
    (hd : ∀ y ∈ Icc a b, DifferentiableAt ℝ f y)
    (hdd : ∀ y ∈ Icc a b, DifferentiableAt ℝ (deriv f) y)
    (hM : ∀ y ∈ Icc a b, ‖deriv (deriv f) y‖ ≤ M) :
    ‖f (x+z)-f x-deriv f x*z‖ ≤ M*‖z‖^2 := by
  let g := fun y : ℝ => f y-deriv f x*y
  have hsub : Icc (x+z) x ⊆ Icc a b :=
    fun y hy => ⟨hxz.1.trans hy.1,hy.2.trans hx.2⟩
  have hg (y : ℝ) (hy : y ∈ Icc (x+z) x) :
      HasDerivAt g (deriv f y-deriv f x) y := by
    have hlin : HasDerivAt (fun z : ℝ => deriv f x*z) (deriv f x) y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul (deriv f x)
    exact (hd y (hsub hy)).hasDerivAt.sub hlin
  have hb (y : ℝ) (hy : y ∈ Icc (x+z) x) : ‖deriv f y-deriv f x‖ ≤ M*‖z‖ := by
    have H := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hdd hM hx (hsub hy)
    apply H.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hz,
      abs_of_nonpos (sub_nonpos.mpr hy.2)]
    linarith [hy.1]
  have hx' : x ∈ Icc (x+z) x := ⟨by linarith,le_rfl⟩
  have hxz' : x+z ∈ Icc (x+z) x := ⟨le_rfl,by linarith⟩
  have H := (convex_Icc (x+z) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hg y hy).hasDerivWithinAt) hb hx' hxz'
  have he : g (x+z)-g x = f (x+z)-f x-deriv f x*z := by unfold g; ring
  rw [he,add_sub_cancel_left] at H
  simpa only [pow_two,mul_assoc] using H

/-- Patch a near-zero power estimate and a bounded tail into one
integrable truncated-power profile. -/
private theorem truncated_power_bound_from_near_and_far
    (J : ℝ → ℝ → ℝ) (A : Set ℝ) (d M N : ℝ) (k : ℕ)
    (hd : 0 < d) (hd1 : d ≤ 1) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hNear : ∀ x ∈ A, ∀ z ∈ Ioo (-d) 0, ‖J x z‖ ≤ M*|z|^k)
    (hFar : ∀ x ∈ A, ∀ z ≤ -d, ‖J x z‖ ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ A, ∀ z < 0, ‖J x z‖ ≤ C*min 1 (|z|^k) := by
  let C := max M (N/d^k)
  refine ⟨C,hM.trans (le_max_left _ _),?_⟩
  intro x hx z hz
  have ha : |z| = -z := abs_of_neg hz
  have hp : 0 < d^k := pow_pos hd _
  by_cases hn : -d < z
  · have H : |z| ≤ 1 := by rw [ha]; linarith
    have H' : |z|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) H
    rw [min_eq_right H']
    exact (hNear x hx z ⟨hn,hz⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) _))
  · have H : d ≤ |z| := by rw [ha]; linarith [le_of_not_gt hn]
    have H' : d^k ≤ min 1 (|z|^k) :=
      le_min (pow_le_one₀ hd.le hd1) (pow_le_pow_left₀ hd.le H _)
    apply (hFar x hx z (le_of_not_gt hn)).trans
    calc
      N = (N/d^k)*(d^k) := by rw [div_mul_cancel₀ _ hp.ne']
      _ ≤ C*(d^k) := mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
      _ ≤ C*min 1 (|z|^k) := mul_le_mul_of_nonneg_left H' (hM.trans (le_max_left _ _))

/-- Uniform in the positive compact reserve: the actual negative-mark kernel
has the first-order BV or second-order UBV integrable profile. This uses no
global moment of the Lévy increments, since large negative jumps enter only
through the bounded negative-extended payoff. -/
theorem solution
    (f : ℝ → ℝ) (hz : ∀ x < 0, f x = 0) (hc : ContinuousOn f (Ici 0))
    (l u : ℝ) (hl : 0 < l) (hlu : l ≤ u)
    (h1 : ContDiffOn ℝ 1 f (Ioi 0)) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (h2 : k = 2 → ContDiffOn ℝ 2 f (Ioi 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc l u, ∀ z < 0,
      ‖SpectrallyNegativeLevy.generatorIntegrand f x z‖ ≤ C*min 1 (|z|^k) := by
  let d := min (l/2) (1/2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd1 : d ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hl' : 0 < l-d := by
    have H : d ≤ l/2 := min_le_left _ _
    linarith
  have hsub : Icc (l-d) u ⊆ Ioi (0 : ℝ) := fun x hx => hl'.trans_le hx.1
  have hdf (x : ℝ) (hx : x ∈ Icc (l-d) u) : DifferentiableAt ℝ f x :=
    (h1.contDiffAt (isOpen_Ioi.mem_nhds (hsub hx))).differentiableAt (by norm_num)
  have hc' : ContinuousOn (deriv f) (Icc (l-d) u) :=
    (h1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := u)).exists_bound_of_continuousOn
    (hc.mono fun y hy => hy.1)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl,hl.le.trans hlu⟩)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM l ⟨sub_le_self _ hd.le,hlu⟩)
  have hf (y : ℝ) (hy : y ≤ u) : ‖f y‖ ≤ B := by
    by_cases h : 0 ≤ y
    · exact hB y ⟨h,hy⟩
    · simp [hz y (lt_of_not_ge h),hB0]
  have hMain (x : ℝ) (hx : x ∈ Icc l u) : x ∈ Icc (l-d) u :=
    ⟨(sub_le_self _ hd.le).trans hx.1,hx.2⟩
  have hFar (x : ℝ) (hx : x ∈ Icc l u) (z : ℝ) (hz : z ≤ -d) :
      ‖SpectrallyNegativeLevy.generatorIntegrand f x z‖ ≤ 2*B+M := by
    have hzn : z ≤ 0 := by linarith
    have H : ‖z * (Ioo (-1 : ℝ) 1).indicator 1 z‖ ≤ 1 := by
      by_cases h : z ∈ Ioo (-1 : ℝ) 1
      · simp only [indicator_of_mem h, Pi.one_apply, mul_one, Real.norm_eq_abs]
        exact abs_le.2 ⟨h.1.le,h.2.le⟩
      · simp [indicator_of_notMem h]
    unfold SpectrallyNegativeLevy.generatorIntegrand
    calc
      _ ≤ ‖f (x+z) - f x‖ + ‖deriv f x*z*(Ioo (-1 : ℝ) 1).indicator 1 z‖ := norm_sub_le _ _
      _ ≤ (‖f (x+z)‖+‖f x‖) + ‖deriv f x‖*1 := by
        rw [mul_assoc, norm_mul]
        exact add_le_add (norm_sub_le _ _) (mul_le_mul_of_nonneg_left H (norm_nonneg _))
      _ ≤ 2*B+M := by
        have h₁ := hf (x+z) ((add_le_of_nonpos_right hzn).trans hx.2)
        have h₂ := hf x hx.2
        have h₃ := hM x (hMain x hx)
        linarith
  have hloc (x : ℝ) (hx : x ∈ Icc l u) (z : ℝ) (hz : z ∈ Ioo (-d) 0) :
      x+z ∈ Icc (l-d) u := by
    exact ⟨by linarith [hx.1,hz.1],by linarith [hx.2,hz.2]⟩
  have hres (x : ℝ) (z : ℝ) (hz : z ∈ Ioo (-d) 0) :
      SpectrallyNegativeLevy.generatorIntegrand f x z = f (x+z)-f x-deriv f x*z := by
    have H : z ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
    simp [SpectrallyNegativeLevy.generatorIntegrand,indicator_of_mem H]
  rcases hk with hk|hk
  · subst k
    apply truncated_power_bound_from_near_and_far _ _ d (2*M) (2*B+M) 1 hd hd1
      (by positivity) (by positivity) ?_ hFar
    intro x hx z hz
    rw [hres x z hz, pow_one, ← Real.norm_eq_abs]
    exact first_order_taylor_bound_on_interval f (l-d) u M x z (hMain x hx)
      (hloc x hx z hz) hdf hM
  · have h2' : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := (h2 hk).deriv_of_isOpen isOpen_Ioi (by norm_num)
    subst k
    have hD (x : ℝ) (hx : x ∈ Icc (l-d) u) : DifferentiableAt ℝ (deriv f) x :=
      (h2'.contDiffAt (isOpen_Ioi.mem_nhds (hsub hx))).differentiableAt (by norm_num)
    obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((h2'.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub)
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK l ⟨sub_le_self _ hd.le,hlu⟩)
    apply truncated_power_bound_from_near_and_far _ _ d K (2*B+M) 2 hd hd1 hK0
      (by positivity) ?_ hFar
    intro x hx z hz
    rw [hres x z hz, ← Real.norm_eq_abs]
    exact second_order_taylor_bound_on_interval f (l-d) u K x z (hMain x hx)
      (hloc x hx z hz) hz.2.le hK0 hdf hD hK

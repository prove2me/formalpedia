-- Prove2me | solution 1 for AdBlocking.Surplus.eq_9
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:08:30.704897+00:00
-- url     : https://prove2.me/submissions/4ae74b34-1539-40b6-8b9a-30ce8edf0257

import Mathlib
import Definitions.hex_9d.hex_2d.Def_AdBlocking_Surplus_Model

open AdBlocking.Surplus MeasureTheory Set
open scoped Classical

private lemma uniform_integrable {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (unifIcc a b) := by
  unfold unifIcc
  split
  next h =>
    have hi : Integrable f (volume.restrict (Icc a b)) := hf.integrableOn_Icc
    exact hi.smul_measure (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr h)))
  next => exact integrable_dirac (by simp)

private lemma uniform_finite (a b : ℝ) : IsFiniteMeasure (unifIcc a b) :=
  (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
    (uniform_integrable continuous_const)

private lemma uniform_support {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ x ∂unifIcc a b, x ∈ Icc a b := by
  unfold unifIcc
  split
  · exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  · simp [hab]

private lemma uniform_tail {a z b : ℝ} (hab : a < b) (haz : a ≤ z) (hzb : z ≤ b)
    (d : ℝ) :
    (∫ x, if z ≤ x then d else 0 ∂unifIcc a b) = (b - z) / (b - a) * d := by
  have hset : Ici z ∩ Icc a b = Icc z b := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, haz.trans h.1, h.2⟩⟩
  have hind : (fun x => if z ≤ x then d else 0) = (Ici z).indicator (fun _ => d) := by
    funext x
    simp [indicator_apply]
  rw [hind, unifIcc, if_pos hab, integral_smul_measure, integral_indicator_const d measurableSet_Ici,
    measureReal_restrict_apply measurableSet_Ici, hset, Real.volume_real_Icc_of_le hzb,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul, smul_eq_mul]
  ring

-- Only benchmark visitors can generate revenue for the publisher. For them the
-- non-download condition is exactly the upper tail of the cost distribution.
private lemma retained_visitors {r t κbar q A V : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hk : 0 < κbar) (hV : V ≤ A) (hs : A - V ≤ κbar) :
    E3 r t κbar
        (fun θ γ κ => if visits q A θ γ ∧ ¬ downloads q A V θ γ κ then 1 else 0) =
      E2 r t (fun θ γ => if visits q A θ γ then (κbar - γ * (A - V)) / κbar else 0) := by
  unfold E3 E2
  apply integral_congr_ae
  filter_upwards with θ
  apply integral_congr_ae
  filter_upwards [uniform_support hr1] with γ hγ
  by_cases hv : visits q A θ γ
  · have hnd (κ : ℝ) : ¬ downloads q A V θ γ κ ↔ γ * (A - V) ≤ κ := by
      rw [downloads, max_eq_left (show 0 ≤ θ * q - γ * A from hv), not_lt]
      constructor <;> intro h <;> linarith
    have hlo := mul_nonneg (hr.le.trans hγ.1) (sub_nonneg.mpr hV)
    have hhi := (mul_le_of_le_one_left (sub_nonneg.mpr hV) hγ.2).trans hs
    simp only [hv, true_and, hnd, if_true]
    rw [uniform_tail hk hlo hhi, sub_zero, mul_one]
  · simp [hv]

-- Average over quality sensitivity first, keeping an arbitrary continuous
-- weight on ad sensitivity.
private lemma weighted_visitors {r t q : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : t ≤ r / (1 + r)) (ht1 : t < 1) (hq : 0 < q)
    (g : ℝ → ℝ) (hg : Continuous g) :
    E2 r t (fun θ γ => if visits q (q / (1 + r)) θ γ then g γ else 0) =
      ∫ γ, (1 - γ / (1 + r)) / (1 - t) * g γ ∂unifIcc r 1 := by
  have htFin := uniform_finite t 1
  have hrFin := uniform_finite r 1
  have hmeas : MeasurableSet {x : ℝ × ℝ | visits q (q / (1 + r)) x.1 x.2} := by
    unfold visits
    exact measurableSet_le measurable_const (by fun_prop)
  have hi : Integrable
      (Function.uncurry (fun θ γ => if visits q (q / (1 + r)) θ γ then g γ else 0))
      ((unifIcc t 1).prod (unifIcc r 1)) := by
    have hi' := (uniform_integrable (a := r) (b := 1) hg).comp_snd (unifIcc t 1)
    exact hi'.indicator hmeas
  unfold E2
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [uniform_support hr1] with γ hγ
  have hd : 0 < 1 + r := by positivity
  have hlo := ht.trans (div_le_div_of_nonneg_right hγ.1 hd.le)
  have hhi : γ / (1 + r) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith [hγ.2])
  have hv (θ : ℝ) : visits q (q / (1 + r)) θ γ ↔ γ / (1 + r) ≤ θ := by
    rw [visits, sub_nonneg, show γ * (q / (1 + r)) = γ / (1 + r) * q by ring,
      mul_le_mul_iff_left₀ hq]
  simp only [hv]
  exact uniform_tail ht1 hlo hhi (g γ)

private lemma sensitivity_average {r : ℝ} (hr1 : r ≤ 1) :
    (∫ γ, (1 + r) * γ - γ ^ 2 ∂unifIcc r 1) = (r ^ 2 + 4 * r + 1) / 6 := by
  rcases hr1.eq_or_lt with h | h
  · subst r
    rw [unifIcc, if_neg (lt_irrefl _), integral_dirac]
    norm_num
  · have hlin : Continuous (fun γ : ℝ => (1 + r) * γ) := by fun_prop
    have hsq : Continuous (fun γ : ℝ => γ ^ 2) := by fun_prop
    rw [unifIcc, if_pos h, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h.le), smul_eq_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h.le,
      intervalIntegral.integral_sub (hlin.intervalIntegrable _ _) (hsq.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    have hne := (sub_pos.mpr h).ne'
    field_simp
    ring

theorem solution :
    ∀ pa c r t κbar q V : ℝ, Standing pa c r t → t ≤ r / (1 + r) →
      0 < q → 0 < κbar → 0 ≤ V → V ≤ q / (1 + r) →
      q / (1 + r) - V ≤ κbar →
      benchRev pa r t q (q / (1 + r)) -
          (pubProfitAB pa c r t κbar q (q / (1 + r)) V + c * q ^ 2) =
        (r ^ 2 + 4 * r + 1) * (q - (1 + r) * V) * q * pa /
          (6 * κbar * (1 + r) ^ 3 * (1 - t)) := by
  intro pa c r t κbar q V h ht hq hk _ hV hs
  obtain ⟨_, _, hr, hr1, _, _⟩ := h
  have hd : 0 < 1 + r := by positivity
  have ht1 : t < 1 := ht.trans_lt ((div_lt_iff₀ hd).mpr (by linarith))
  have ht' := sub_pos.mpr ht1
  unfold benchRev pubProfitAB demand
  rw [sub_add_cancel, ← mul_sub, retained_visitors hr hr1 hk hV hs,
    weighted_visitors hr hr1 ht ht1 hq (fun _ => 1) continuous_const,
    weighted_visitors hr hr1 ht ht1 hq (fun γ => (κbar - γ * (q / (1 + r) - V)) / κbar)
      (by fun_prop)]
  have hi : Continuous (fun γ : ℝ => (1 - γ / (1 + r)) / (1 - t) * 1) := by fun_prop
  have hj : Continuous (fun γ : ℝ => (1 - γ / (1 + r)) / (1 - t) *
      ((κbar - γ * (q / (1 + r) - V)) / κbar)) := by fun_prop
  rw [← integral_sub (uniform_integrable hi) (uniform_integrable hj)]
  have he (γ : ℝ) : (1 - γ / (1 + r)) / (1 - t) * 1 -
      (1 - γ / (1 + r)) / (1 - t) * ((κbar - γ * (q / (1 + r) - V)) / κbar) =
      ((q / (1 + r) - V) / (κbar * (1 + r) * (1 - t))) * ((1 + r) * γ - γ ^ 2) := by
    field_simp
    ring
  simp_rw [he]
  rw [integral_const_mul, sensitivity_average hr1]
  field_simp

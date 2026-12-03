-- Prove2me | solution 1 for ContinualCounting.lemma_8_lpt21
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:42:15.728035+00:00
-- url     : https://prove2.me/submissions/0d590c69-6b7a-4125-a6dc-7c39c5d7f76a

import Mathlib


/-!
Proof. Replace `f` by `g = f` on `(0, ∞)`, `g = ⊤` elsewhere; `g` is antitone, hence measurable.
Substituting `x = a^t` turns the left side into `t · K_{t-1}`, `K_n = ∫_{a>0} a^n g(a)^{n+1}`.
Induction: `(n+1) K_n ≤ I^{n+1}`, `I = ∫ g`. Step: `K_n · I = ∫∫ a^n g(a)^{n+1} g(b)`; split into
`b < a` (`g b ≥ g a`, inner measure `a`) giving `K_{n+1}`, and `a < b` (`g a ≥ g b`,
`∫_0^b a^n = b^{n+1}/(n+1)`) giving `K_{n+1}/(n+1)`. So `(n+2) K_{n+1} ≤ (n+1) K_n · I`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ContinualCountingL8

lemma pow_int (n : ℕ) (b : ℝ) (hb : 0 < b) :
    ((n : ℝ≥0∞) + 1) * ∫⁻ a in Ioi (0 : ℝ), (if a < b then ENNReal.ofReal a ^ n else 0)
      = ENNReal.ofReal b ^ (n + 1) := by
  have h1 : ∫⁻ a in Ioi (0 : ℝ), (if a < b then ENNReal.ofReal a ^ n else 0)
      = ∫⁻ a in Ioo (0 : ℝ) b, ENNReal.ofReal (a ^ n) := by
    have : (fun a : ℝ => if a < b then ENNReal.ofReal a ^ n else 0)
        = (Iio b).indicator (fun a => ENNReal.ofReal a ^ n) := by
      ext a; simp [indicator_apply]
    rw [this, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun a ha => ?_)
    rw [ENNReal.ofReal_pow ha.1.le]
  have hint : IntegrableOn (fun a : ℝ => a ^ n) (Ioo 0 b) :=
    (continuous_pow n).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioo).mono (fun a ha => pow_nonneg ha.1.le n)),
    integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le hb.le, integral_pow,
    ← ENNReal.ofReal_pow hb.le, zero_pow (by omega), sub_zero, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

lemma step (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hanti : Antitone g) (n : ℕ) :
    ((n : ℝ≥0∞) + 2) * ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a ^ (n + 1) * g a ^ (n + 2)
      ≤ ((n : ℝ≥0∞) + 1) * (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a ^ n * g a ^ (n + 1))
          * ∫⁻ a in Ioi (0 : ℝ), g a := by
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  set w : ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal a ^ n * g a ^ (n + 1) with hwdef
  have hw : Measurable w := by fun_prop
  set K' := ∫⁻ a, ENNReal.ofReal a ^ (n + 1) * g a ^ (n + 2) ∂μ
  have hmeas_lt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have hmeas_gt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have hm1 : Measurable (Function.uncurry fun a b : ℝ => if b < a then w a * g a else 0) :=
    Measurable.ite hmeas_lt (by fun_prop) measurable_const
  have hm2 : Measurable (Function.uncurry fun a b : ℝ => if a < b then w a * g b else 0) :=
    Measurable.ite hmeas_gt (by fun_prop) measurable_const
  -- the double integral
  have hA : (∫⁻ a, w a ∂μ) * ∫⁻ a, g a ∂μ = ∫⁻ a, ∫⁻ b, w a * g b ∂μ ∂μ := by
    rw [← lintegral_mul_const _ hw]
    congr 1; ext a
    rw [lintegral_const_mul _ hg]
  have hB : ∫⁻ a, ∫⁻ b, (if b < a then w a * g a else 0) ∂μ ∂μ
      + ∫⁻ a, ∫⁻ b, (if a < b then w a * g b else 0) ∂μ ∂μ ≤ ∫⁻ a, ∫⁻ b, w a * g b ∂μ ∂μ := by
    have hm1' : Measurable fun a => ∫⁻ b, (if b < a then w a * g a else 0) ∂μ :=
      hm1.lintegral_prod_right'
    rw [← lintegral_add_left hm1']
    refine lintegral_mono (fun a => ?_)
    have hm1a : Measurable fun b : ℝ => if b < a then w a * g a else 0 :=
      hm1.comp measurable_prodMk_left
    rw [← lintegral_add_left hm1a]
    refine lintegral_mono (fun b => ?_)
    rcases lt_trichotomy b a with h | h | h
    · simp only [if_pos h, if_neg (not_lt.mpr h.le), add_zero]
      gcongr; exact hanti h.le
    · simp [h]
    · simp [if_neg (not_lt.mpr h.le), if_pos h]
  have hT1 : ∫⁻ a, ∫⁻ b, (if b < a then w a * g a else 0) ∂μ ∂μ = K' := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun a ha => ?_)
    have ha : 0 < a := ha
    have : (fun b : ℝ => if b < a then w a * g a else 0) = (Iio a).indicator (fun _ => w a * g a) := by
      ext b; simp [indicator_apply]
    rw [this, lintegral_indicator_const measurableSet_Iio, hμ,
      Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo, sub_zero, hwdef]
    ring
  have hT2 : K' ≤ ((n : ℝ≥0∞) + 1) * ∫⁻ a, ∫⁻ b, (if a < b then w a * g b else 0) ∂μ ∂μ := by
    rw [lintegral_lintegral_swap hm2.aemeasurable]
    calc K' = ∫⁻ b, g b ^ (n + 2) * (((n : ℝ≥0∞) + 1) *
          ∫⁻ a, (if a < b then ENNReal.ofReal a ^ n else 0) ∂μ) ∂μ := by
          refine setLIntegral_congr_fun measurableSet_Ioi (fun b hb => ?_)
          rw [pow_int n b hb]; ring
      _ = ((n : ℝ≥0∞) + 1) * ∫⁻ b, g b ^ (n + 2) *
          ∫⁻ a, (if a < b then ENNReal.ofReal a ^ n else 0) ∂μ ∂μ := by
          rw [← lintegral_const_mul' _ _ (by simp)]
          congr 1; ext b; ring
      _ ≤ _ := by
          gcongr with b
          rw [← lintegral_const_mul _ (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)]
          refine lintegral_mono (fun a => ?_)
          split_ifs with h
          · simp only [hwdef]
            calc g b ^ (n + 2) * ENNReal.ofReal a ^ n
                = ENNReal.ofReal a ^ n * g b ^ (n + 1) * g b := by ring
              _ ≤ ENNReal.ofReal a ^ n * g a ^ (n + 1) * g b := by gcongr; exact hanti h.le
          · simp
  calc ((n : ℝ≥0∞) + 2) * K' = ((n : ℝ≥0∞) + 1) * K' + K' := by ring
    _ ≤ ((n : ℝ≥0∞) + 1) * K' + ((n : ℝ≥0∞) + 1) *
          ∫⁻ a, ∫⁻ b, (if a < b then w a * g b else 0) ∂μ ∂μ := by gcongr
    _ = ((n : ℝ≥0∞) + 1) * (∫⁻ a, ∫⁻ b, (if b < a then w a * g a else 0) ∂μ ∂μ
          + ∫⁻ a, ∫⁻ b, (if a < b then w a * g b else 0) ∂μ ∂μ) := by rw [hT1]; ring
    _ ≤ ((n : ℝ≥0∞) + 1) * ((∫⁻ a, w a ∂μ) * ∫⁻ a, g a ∂μ) := by rw [hA]; gcongr
    _ = _ := by ring

lemma main (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hanti : Antitone g) (n : ℕ) :
    ((n : ℝ≥0∞) + 1) * ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a ^ n * g a ^ (n + 1)
      ≤ (∫⁻ a in Ioi (0 : ℝ), g a) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ((↑(n + 1) : ℝ≥0∞) + 1) * ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a ^ (n + 1) * g a ^ (n + 1 + 1)
        = ((n : ℝ≥0∞) + 2) * ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a ^ (n + 1) * g a ^ (n + 2) := by
          push_cast; ring_nf
      _ ≤ _ := step g hg hanti n
      _ ≤ (∫⁻ a in Ioi (0 : ℝ), g a) ^ (n + 1) * ∫⁻ a in Ioi (0 : ℝ), g a := by gcongr
      _ = _ := by rw [pow_succ _ (n + 1)]

end ContinualCountingL8

open ContinualCountingL8 in
theorem solution (f : ℝ → ℝ≥0∞) (hf : AntitoneOn f (Set.Ioi 0)) (t : ℕ) (ht : 0 < t) :
    ∫⁻ x in Set.Ioi (0 : ℝ), f (x ^ ((1 : ℝ) / t)) ^ t ≤ (∫⁻ x in Set.Ioi (0 : ℝ), f x) ^ t := by
  set g : ℝ → ℝ≥0∞ := fun y => if 0 < y then f y else ⊤ with hgdef
  have hanti : Antitone g := by
    intro x y hxy
    simp only [hgdef]
    split_ifs with h1 h2 h2
    · exact hf h2 h1 hxy
    · exact le_top
    · exact absurd (h2.trans_le hxy) h1
    · exact le_rfl
  have hg : Measurable g := hanti.measurable
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hR : ∫⁻ x in Set.Ioi (0 : ℝ), f x = ∫⁻ x in Set.Ioi (0 : ℝ), g x :=
    setLIntegral_congr_fun measurableSet_Ioi (fun x hx => by simp [hgdef, mem_Ioi.mp hx])
  have hL : ∫⁻ x in Set.Ioi (0 : ℝ), f (x ^ ((1 : ℝ) / (n + 1 : ℕ))) ^ (n + 1)
      = ((n : ℝ≥0∞) + 1) * ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a ^ n * g a ^ (n + 1) := by
    have himg : (fun a : ℝ => a ^ (n + 1)) '' Ioi 0 = Ioi 0 := by
      ext x
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨a, ha, rfl⟩; positivity
      · intro hx
        refine ⟨x ^ ((n + 1 : ℕ)⁻¹ : ℝ), by positivity, ?_⟩
        exact Real.rpow_inv_natCast_pow hx.le (by omega)
    have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ))
      (f := fun a : ℝ => a ^ (n + 1)) (f' := fun a => ((n + 1 : ℕ) : ℝ) * a ^ n) measurableSet_Ioi
      (fun x _ => by simpa using (hasDerivAt_pow (n + 1) x).hasDerivWithinAt)
      (fun x hx y hy hxy => by
        exact (pow_left_inj₀ (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le (by omega : n + 1 ≠ 0)).mp hxy)
      (fun x => f (x ^ ((1 : ℝ) / (n + 1 : ℕ))) ^ (n + 1))
    rw [himg] at hcv
    rw [hcv, ← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun a ha => ?_)
    have ha : 0 < a := ha
    have h1 : (a ^ (n + 1)) ^ ((1 : ℝ) / (n + 1 : ℕ)) = a := by
      rw [one_div]; exact Real.pow_rpow_inv_natCast ha.le (by omega)
    simp only [h1, hgdef, if_pos ha]
    rw [abs_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow ha.le, ENNReal.ofReal_natCast]
    push_cast
    ring
  rw [hL, hR]
  exact main g hg hanti n

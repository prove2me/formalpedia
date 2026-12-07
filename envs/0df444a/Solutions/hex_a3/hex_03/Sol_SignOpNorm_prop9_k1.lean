-- Prove2me | solution 1 for SignOpNorm.prop9_k1
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-07T19:05:41.835859+00:00
-- url     : https://prove2.me/submissions/68fddc61-3e91-4d12-9042-96864eeb8d5b

import Theorems.hex_1a.hex_7d.Thm_SignOpNorm_lemma4_C1_lipschitz
import Theorems.hex_0b.hex_2c.Thm_SignOpNorm_lemma7_core_estimate
open SignOpNorm

theorem solution (f : ℝ → ℝ) (hf : IsCk 1 f) (a b : ℝ)
    (ha : ∀ x ∈ I, |f x| ≤ a) (hb : ∀ x ∈ I, |iderivI 1 f x| ≤ b) :
    |J f| ≤ M * (a + b) ∧ (|J f| = M * (a + b) → a = 0 ∧ b = 0) := by
  -- Numerics: `0 < c₀ < 1`.
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hc0pos : 0 < c0 := by unfold c0; nlinarith
  have hc0lt1 : c0 < 1 := by unfold c0; nlinarith
  -- Lemma 4: `f` is `b`-Lipschitz on `I`.
  have hb' : ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ b * |x - y| := fun x hx y hy =>
    (lemma4_C1_lipschitz f hf b hb y hy x hx).2
  -- The same bounds for `-f`.
  have han : ∀ x ∈ I, |(fun x => -f x) x| ≤ a := fun x hx => by
    show |-f x| ≤ a
    rw [abs_neg]
    exact ha x hx
  have hbn : ∀ x ∈ I, ∀ y ∈ I,
      |(fun x => -f x) x - (fun x => -f x) y| ≤ b * |x - y| := fun x hx y hy => by
    show |-f x - -f y| ≤ b * |x - y|
    rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]
    exact hb' x hx y hy
  have hJneg : J (fun x => -f x) = -J f := by
    unfold J
    simp only [mul_neg, intervalIntegral.integral_neg]
  -- `f` is differentiable at the interior points `±c₀`.
  have hdiff : DifferentiableOn ℝ f I :=
    (show ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) f I from hf).differentiableOn (by norm_num)
  have hdat : ∀ x, -1 < x → x < 1 → DifferentiableAt ℝ f x := fun x h1 h2 =>
    (hdiff x ⟨h1.le, h2.le⟩).differentiableAt (Icc_mem_nhds h1 h2)
  have hd1 : DifferentiableAt ℝ f c0 := hdat c0 (by linarith) hc0lt1
  have hd2 : DifferentiableAt ℝ f (-c0) := hdat (-c0) (by linarith) (by linarith)
  -- Kink argument: `h_g = min(2a, 2bx)` with `a = c₀ b` has a corner at `c₀` unless `b = 0`.
  have kink : ∀ g : ℝ → ℝ, DifferentiableAt ℝ g c0 → DifferentiableAt ℝ g (-c0) →
      0 ≤ b → a = c0 * b →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, hfun g x = min (2 * a) (2 * b * x)) → b = 0 := by
    intro g hg1 hg2 hb0 hac hh
    have hD : DifferentiableAt ℝ (hfun g) c0 := by
      have h2 : DifferentiableAt ℝ (fun x => g (-x)) c0 :=
        (show DifferentiableAt ℝ g ((fun x : ℝ => -x) c0) from hg2).comp c0 differentiableAt_id.neg
      exact hg1.sub h2
    have hHD := hD.hasDerivAt
    have hc0mem : c0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0pos.le, hc0lt1.le⟩
    have hval : hfun g c0 = 2 * a := by
      rw [hh c0 hc0mem, hac]
      exact min_eq_left (by nlinarith)
    have hR : HasDerivWithinAt (hfun g) 0 (Set.Ici c0) c0 := by
      apply (hasDerivWithinAt_const c0 (Set.Ici c0) (2 * a)).congr_of_eventuallyEq
      · filter_upwards [inter_mem_nhdsWithin (Set.Ici c0) (Iio_mem_nhds hc0lt1)] with y hy
        have hy1 : c0 ≤ y := hy.1
        have hy2 : y < 1 := hy.2
        rw [hh y ⟨by linarith, hy2.le⟩, hac]
        exact min_eq_left (by nlinarith)
      · exact hval
    have hL : HasDerivWithinAt (hfun g) (2 * b) (Set.Iic c0) c0 := by
      have hlin : HasDerivWithinAt (fun x => 2 * b * x) (2 * b) (Set.Iic c0) c0 := by
        simpa using ((hasDerivAt_id c0).const_mul (2 * b)).hasDerivWithinAt
      apply hlin.congr_of_eventuallyEq
      · filter_upwards [inter_mem_nhdsWithin (Set.Iic c0) (Ioi_mem_nhds hc0pos)] with y hy
        have hy1 : y ≤ c0 := hy.1
        have hy2 : 0 < y := hy.2
        rw [hh y ⟨hy2.le, by linarith⟩, hac]
        exact min_eq_right (by nlinarith)
      · rw [hval, hac]
        ring
    have e1 := (uniqueDiffWithinAt_Ici c0).eq_deriv _ hHD.hasDerivWithinAt hR
    have e2 := (uniqueDiffWithinAt_Iic c0).eq_deriv _ hHD.hasDerivWithinAt hL
    linarith
  -- Lemma 7 for `f` and for `-f`.
  obtain ⟨-, ha0, hb0, ⟨-, hJP, hP, -⟩, -, hE⟩ := lemma7_core_estimate f a b ha hb'
  obtain ⟨-, -, -, ⟨-, hJPn, -, -⟩, -, hEn⟩ :=
    lemma7_core_estimate (fun x => -f x) a b han hbn
  rw [hJneg] at hJPn hEn
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun heq => ?_⟩
  rcases abs_cases (J f) with ⟨habs, _⟩ | ⟨habs, _⟩
  · rw [habs] at heq
    obtain ⟨hac, hh⟩ := hE heq
    have hb00 := kink f hd1 hd2 hb0 hac hh
    exact ⟨by rw [hac, hb00, mul_zero], hb00⟩
  · rw [habs] at heq
    obtain ⟨hac, hh⟩ := hEn heq
    have hb00 := kink (fun x => -f x) hd1.neg hd2.neg hb0 hac hh
    exact ⟨by rw [hac, hb00, mul_zero], hb00⟩

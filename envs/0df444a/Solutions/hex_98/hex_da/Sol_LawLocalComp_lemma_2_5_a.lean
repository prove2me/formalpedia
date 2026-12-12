-- Prove2me | solution 1 for LawLocalComp.lemma_2_5_a
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T20:37:47.06455+00:00
-- url     : https://prove2.me/submissions/cbabd21b-9466-4a27-ad13-df621113e6fa

import Mathlib

theorem solution (f : ℝ → ℝ) (x₀ w κ : ℝ) (hw : 0 < w) (h1 : DifferentiableOn ℝ f (Set.Icc x₀ (x₀ + w)))
    (h2 : DifferentiableOn ℝ (derivWithin f (Set.Icc x₀ (x₀ + w))) (Set.Icc x₀ (x₀ + w)))
    (h3 : ∀ x ∈ Set.Icc x₀ (x₀ + w),
      κ ≤ derivWithin (derivWithin f (Set.Icc x₀ (x₀ + w))) (Set.Icc x₀ (x₀ + w)) x) :
    ∀ α₀ α₁ : ℝ, ∃ x ∈ Set.Icc x₀ (x₀ + w), κ * w ^ 2 / 16 ≤ |f x - (α₀ + α₁ * x)| := by
  intro α₀ α₁
  set I := Set.Icc x₀ (x₀ + w) with hI
  set G : ℝ → ℝ := fun x => f x - (α₀ + α₁ * x) - κ * x ^ 2 / 2 with hG
  have hint : interior I = Set.Ioo x₀ (x₀ + w) := interior_Icc
  have hnhds : ∀ x ∈ Set.Ioo x₀ (x₀ + w), I ∈ nhds x := fun x hx =>
    Icc_mem_nhds hx.1 hx.2
  have hfd : ∀ x ∈ Set.Ioo x₀ (x₀ + w), HasDerivAt f (derivWithin f I x) x := by
    intro x hx
    have : DifferentiableAt ℝ f x := (h1 x (Set.Ioo_subset_Icc_self hx)).differentiableAt (hnhds x hx)
    rw [derivWithin_of_mem_nhds (hnhds x hx)]
    exact this.hasDerivAt
  have hf'd : ∀ x ∈ Set.Ioo x₀ (x₀ + w), HasDerivAt (derivWithin f I) (derivWithin (derivWithin f I) I x) x := by
    intro x hx
    have : DifferentiableAt ℝ (derivWithin f I) x := (h2 x (Set.Ioo_subset_Icc_self hx)).differentiableAt (hnhds x hx)
    rw [derivWithin_of_mem_nhds (hnhds x hx)]
    exact this.hasDerivAt
  have hdf : ∀ x ∈ Set.Ioo x₀ (x₀ + w), deriv f x = derivWithin f I x := fun x hx => (hfd x hx).deriv
  have hdG : ∀ x ∈ Set.Ioo x₀ (x₀ + w), HasDerivAt G (derivWithin f I x - α₁ - κ * x) x := by
    intro x hx
    have := ((hfd x hx).sub (((hasDerivAt_id x).const_mul α₁).const_add α₀)).sub
      ((((hasDerivAt_pow 2 x).const_mul κ).div_const 2))
    refine HasDerivAt.congr_deriv (f' := _) this ?_
    simp; ring
  have hdG' : ∀ x ∈ Set.Ioo x₀ (x₀ + w), deriv G x = derivWithin f I x - α₁ - κ * x := fun x hx => (hdG x hx).deriv
  have hdd : ∀ x ∈ Set.Ioo x₀ (x₀ + w), HasDerivAt (deriv G) (derivWithin (derivWithin f I) I x - κ) x := by
    intro x hx
    have e : deriv G =ᶠ[nhds x] fun y => derivWithin f I y - α₁ - κ * y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hdG' y hy
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    have := (((hf'd x hx).sub_const α₁).sub ((hasDerivAt_id x).const_mul κ))
    convert this using 1
    · funext y; simp [Pi.sub_apply]
    · simp
  have hconv : ConvexOn ℝ I G := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · have : ContinuousOn f I := h1.continuousOn
      fun_prop
    · rw [hint]; intro x hx; exact (hdG x hx).differentiableAt.differentiableWithinAt
    · rw [hint]; intro x hx; exact (hdd x hx).differentiableAt.differentiableWithinAt
    · rw [hint]; intro x hx
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id]
      rw [(hdd x hx).deriv]
      have := h3 x (Set.Ioo_subset_Icc_self hx)
      linarith
  have ha : x₀ ∈ I := ⟨le_refl _, by linarith⟩
  have hb : x₀ + w ∈ I := ⟨by linarith, le_refl _⟩
  have hm : x₀ + w / 2 ∈ I := ⟨by linarith, by linarith⟩
  have key := hconv.2 ha hb (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at key
  have e : (1/2 : ℝ) * x₀ + 1/2 * (x₀ + w) = x₀ + w / 2 := by ring
  rw [e] at key
  simp only [hG] at key
  by_cases hκ : κ ≤ 0
  · refine ⟨x₀, ha, ?_⟩
    have : κ * w ^ 2 / 16 ≤ 0 := by
      have : 0 ≤ w ^ 2 := sq_nonneg _
      nlinarith
    exact this.trans (abs_nonneg _)
  push Not at hκ
  set A := f x₀ - (α₀ + α₁ * x₀)
  set B := f (x₀ + w) - (α₀ + α₁ * (x₀ + w))
  set M := f (x₀ + w / 2) - (α₀ + α₁ * (x₀ + w / 2))
  have hsum : κ * w ^ 2 / 4 ≤ A + B - 2 * M := by
    nlinarith [key]
  by_contra hcon
  push Not at hcon
  have c1 := hcon x₀ ha
  have c2 := hcon (x₀ + w) hb
  have c3 := hcon (x₀ + w / 2) hm
  have := le_abs_self A
  have := neg_abs_le M
  have := le_abs_self B
  simp only [A, B, M] at *
  linarith

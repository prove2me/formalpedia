-- Prove2me | solution 1 for CarbonPricingTraffic.proposition_4_2_psd_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:53:04.730353+00:00
-- url     : https://prove2.me/submissions/603d3814-1d81-4d55-b3d6-475379fdd722

import Mathlib

theorem solution {P : Type} [Fintype P] (Ψ : (P → ℝ) → ℝ)
    (DΨ : (P → ℝ) → ((P → ℝ) →L[ℝ] ℝ)) (g : (P → ℝ) → (P → ℝ))
    (Jg : (P → ℝ) → ((P → ℝ) →L[ℝ] (P → ℝ)))
    (hΨ : ∀ x, HasFDerivAt Ψ (DΨ x) x) (hgrad : ∀ x v, DΨ x v = g x ⬝ᵥ v)
    (hg : ∀ x, HasFDerivAt g (Jg x) x) (hpsd : ∀ x v, 0 ≤ Jg x v ⬝ᵥ v) :
    ConvexOn ℝ Set.univ Ψ := by
  -- convexity along every line
  have line : ∀ x v : P → ℝ, ConvexOn ℝ Set.univ (fun t : ℝ => Ψ (x + t • v)) := by
    intro x v
    have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t := by
      intro t
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Ψ (x + s • v)) (g (x + t • v) ⬝ᵥ v) t := by
      intro t
      have hD : HasFDerivAt Ψ (DΨ (x + t • v)) ((fun s : ℝ => x + s • v) t) := hΨ _
      have := hD.comp_hasDerivAt t (hγ t)
      rw [hgrad] at this
      simpa [Function.comp_def] using this
    have hψ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => g (x + s • v) ⬝ᵥ v) (Jg (x + t • v) v ⬝ᵥ v) t := by
      intro t
      have hD : HasFDerivAt g (Jg (x + t • v)) ((fun s : ℝ => x + s • v) t) := hg _
      have hgγ := hD.comp_hasDerivAt t (hγ t)
      have hcomp : ∀ p, HasDerivAt (fun s : ℝ => g (x + s • v) p * v p) (Jg (x + t • v) v p * v p) t :=
        fun p => ((hasDerivAt_pi.mp hgγ) p).mul_const (v p)
      have := HasDerivAt.fun_sum (u := Finset.univ) (fun p _ => hcomp p)
      simpa [dotProduct] using this
    have hderiv : deriv (fun s : ℝ => Ψ (x + s • v)) = fun t => g (x + t • v) ⬝ᵥ v :=
      funext fun t => (hφ t).deriv
    apply Monotone.convexOn_univ_of_deriv (fun t => (hφ t).differentiableAt)
    rw [hderiv]
    apply monotone_of_deriv_nonneg (fun t => (hψ t).differentiableAt)
    intro t
    rw [(hψ t).deriv]
    exact hpsd _ _
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hc := (line x (y - x)).2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul,
    add_sub_cancel] at hc
  have e : a • x + b • y = x + b • (y - x) := by
    obtain rfl : a = 1 - b := by linarith
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [e]
  exact hc

-- Prove2me | solution 1 for FlowCalculus.fderiv_comp_time_space_apply
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T23:27:32.098356+00:00
-- url     : https://prove2.me/submissions/0e80fd26-8805-4e6a-a59b-93e3db9cdddd

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic



set_option autoImplicit false

theorem FlowCalculus.fderiv_comp_time_space_apply_aux {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ → E → E) (f : X → ℝ) (g : X → E) (x : X)
    (hΦ : DifferentiableAt ℝ (fun p : ℝ × E => Φ p.1 p.2) (f x, g x))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (w : X) :
    fderiv ℝ (fun y => Φ (f y) (g y)) x w =
      fderiv ℝ f x w • deriv (fun s => Φ s (g x)) (f x) +
        fderiv ℝ (Φ (f x)) (g x) (fderiv ℝ g x w) := by
  have hunc : ∀ (t : ℝ) (y : E), DifferentiableAt ℝ (fun p : ℝ × E => Φ p.1 p.2) (t, y) →
      ∀ (a : ℝ) (v : E), fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (t, y) (a, v) =
        a • deriv (fun s => Φ s y) t + fderiv ℝ (Φ t) y v := by
    intro t y hΦ a v
    have h1 : HasFDerivAt (fun s : ℝ => Φ s y)
        ((fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (t, y)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E))) t := by
      exact hΦ.hasFDerivAt.comp t ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const y t))
    have h2 : HasFDerivAt (Φ t)
        ((fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (t, y)).comp
          ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) y := by
      exact hΦ.hasFDerivAt.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
    have hsplit : ((a, v) : ℝ × E) = a • ((1 : ℝ), (0 : E)) + ((0 : ℝ), v) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, h1.hasDerivAt.deriv, h2.fderiv]
    simp
  have h3 := hΦ.hasFDerivAt.comp x (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  rw [show (fun y => Φ (f y) (g y)) = (fun p : ℝ × E => Φ p.1 p.2) ∘ (fun y => (f y, g y)) from rfl,
    h3.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  exact hunc (f x) (g x) hΦ _ _

open FlowCalculus

theorem solution {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ → E → E) (f : X → ℝ) (g : X → E) (x : X)
    (hΦ : DifferentiableAt ℝ (fun p : ℝ × E => Φ p.1 p.2) (f x, g x))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (w : X) :
    fderiv ℝ (fun y => Φ (f y) (g y)) x w =
      fderiv ℝ f x w • deriv (fun s => Φ s (g x)) (f x) +
        fderiv ℝ (Φ (f x)) (g x) (fderiv ℝ g x w) :=
  FlowCalculus.fderiv_comp_time_space_apply_aux Φ f g x hΦ hf hg w

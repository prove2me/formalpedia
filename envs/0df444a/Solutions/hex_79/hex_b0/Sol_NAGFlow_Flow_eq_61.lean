-- Prove2me | solution 1 for NAGFlow.Flow.eq_61
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:59.228348+00:00
-- url     : https://prove2.me/submissions/97d16fa2-122d-481c-b7fe-af75984ca1a0

import Mathlib
import Definitions.hex_44.hex_c2.Def_NAGFlow_Flow_Setting

open Set NAGFlow.Flow
open scoped InnerProductSpace

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : V → ℝ) (gradf : V → V) (μ γ₀ : ℝ) (hf : NAGFlow.PredCorr.IsS1 f gradf μ) (hγ₀ : 0 < γ₀)
    (xstar : V) (hxstar : ∀ y, f xstar ≤ f y) (x₀ v₀ : V) (x v : ℝ → V)
    (hsol : IsSys56 f gradf μ (gammaFn μ γ₀) x₀ v₀ x v) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (lyapFlow f xstar (gammaFn μ γ₀) x v)
      (⟪gradf (x t), dI x t⟫_ℝ + dI (gammaFn μ γ₀) t / 2 * ‖v t - xstar‖ ^ 2
        + gammaFn μ γ₀ t * ⟪dI v t, v t - xstar⟫_ℝ) (Ici 0) t ∧
    HasDerivWithinAt (lyapFlow f xstar (gammaFn μ γ₀) x v)
      (⟪gradf (x t), dI x t⟫_ℝ + (μ - gammaFn μ γ₀ t) / 2 * ‖v t - xstar‖ ^ 2
        + ⟪μ • (x t - v t) - gradf (x t), v t - xstar⟫_ℝ) (Ici 0) t := by
  have hx : HasDerivWithinAt x (dI x t) (Ici 0) t :=
    (hsol.contDiff_x.differentiableOn_one t ht).hasDerivWithinAt
  have hv : HasDerivWithinAt v (dI v t) (Ici 0) t :=
    (hsol.contDiff_v.differentiableOn_one t ht).hasDerivWithinAt
  have hfx : HasDerivWithinAt (f ∘ x) ⟪gradf (x t), dI x t⟫_ℝ (Ici 0) t :=
    (hf.hasGrad (x t)).hasFDerivAt.comp_hasDerivWithinAt t hx
  have hγ : HasDerivWithinAt (gammaFn μ γ₀) (μ - gammaFn μ γ₀ t) (Ici 0) t := by
    rw [show μ - gammaFn μ γ₀ t = (γ₀ - μ) * (Real.exp (-t) * (-1)) by
      unfold gammaFn; ring]
    exact (((hasDerivAt_id' t).neg.exp.const_mul (γ₀ - μ)).const_add μ).hasDerivWithinAt
  have hγeq : dI (gammaFn μ γ₀) t = μ - gammaFn μ γ₀ t :=
    hγ.derivWithin (uniqueDiffOn_Ici 0 t ht)
  rw [hγeq, ← hsol.eq_v t ht, real_inner_smul_left, and_self]
  have hsq := (hv.sub_const xstar).norm_sq
  rw [add_assoc, show gammaFn μ γ₀ t * ⟪dI v t, v t - xstar⟫_ℝ =
      gammaFn μ γ₀ t / 2 * (2 * ⟪v t - xstar, dI v t⟫_ℝ) by
    rw [real_inner_comm]; ring]
  exact (hfx.sub_const (f xstar)).add ((hγ.div_const 2).mul hsq)

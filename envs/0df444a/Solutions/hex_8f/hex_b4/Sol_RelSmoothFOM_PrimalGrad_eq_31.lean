-- Prove2me | solution 1 for RelSmoothFOM.PrimalGrad.eq_31
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:01.83668+00:00
-- url     : https://prove2.me/submissions/bd228ad5-5df9-4df9-842a-b08c7450ba90

import Mathlib
import Definitions.hex_98.hex_62.Def_RelSmoothFOM_PrimalGrad_Setting
import Theorems.hex_ed.hex_da.Thm_RelSmoothFOM_PrimalGrad_theorem_3_1
import Theorems.hex_e8.hex_83.Thm_RelSmoothFOM_PrimalGrad_ck_identity

open RelSmoothFOM.PrimalGrad

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (hQ : Convex ℝ Q)
    (f h : E → ℝ) (hfd : ∀ x ∈ Q, DifferentiableAt ℝ f x) (hfc : ConvexOn ℝ Q f)
    (hhd : ∀ x ∈ Q, DifferentiableAt ℝ h x) (hhc : ConvexOn ℝ Q h)
    (L μ : ℝ) (hL : 0 < L) (hμ : 0 < μ) (hμL : μ < L)
    (hsm : IsRelSmooth Q f h L) (hsc : IsRelStronglyConvex Q f h μ)
    (x : ℕ → E) (hrun : IsPrimalGradientRun Q f h L x) :
    ∀ k : ℕ, 1 ≤ k → ∀ u ∈ Q,
      f (x k) - f u
          ≤ (1 / ∑ i ∈ Finset.Icc 1 k, (L / (L - μ)) ^ i) * (L * bregman h u (x 0)) ∧
      (1 / ∑ i ∈ Finset.Icc 1 k, (L / (L - μ)) ^ i) * (L * bregman h u (x 0))
          = μ * bregman h u (x 0) / ((1 + μ / (L - μ)) ^ k - 1) := by
  intro k hk u hu
  have hc := (RelSmoothFOM.PrimalGrad.ck_identity L μ hL hμ.le hμL k hk).1 hμ
  have hmain := (RelSmoothFOM.PrimalGrad.theorem_3_1 Q hQ f h hfd hfc hhd hhc
    L μ hL hμ.le hμL hsm hsc x hrun).2.2 hμ k hk u hu
  have heq :
      (1 / ∑ i ∈ Finset.Icc 1 k, (L / (L - μ)) ^ i) * (L * bregman h u (x 0))
        = μ * bregman h u (x 0) / ((1 + μ / (L - μ)) ^ k - 1) := by
    rw [hc, div_mul_eq_mul_div]
    rw [mul_left_comm μ L (bregman h u (x 0))]
    exact mul_div_mul_left _ _ (ne_of_gt hL)
  exact ⟨heq.symm ▸ hmain.1, heq⟩

-- Prove2me | solution 1 for SqueezeSense.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-11T23:30:28.802959+00:00
-- url     : https://prove2.me/submissions/2145d5d2-651a-48a0-b71a-698d81a89ff5

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol

/-!
# Lemma 5 (C5, C7): the convolution of two multivariate Gaussians

For positive semidefinite `V₁ V₂` and means `m₁ m₂`,

  `N[m₁, V₁] ∗ N[m₂, V₂] = N[m₁ + m₂, V₁ + V₂]`,

and consequently the law of `r₁ + r₂` for independent `rᵢ ∼ N[mᵢ, Vᵢ]` is `N[m₁+m₂, V₁+V₂]`.

Both clauses follow from the characteristic function of `multivariateGaussian` (Mathlib's
`ProbabilityTheory.charFun_multivariateGaussian`) together with the multiplicativity of
`charFun` under convolution (`MeasureTheory.charFun_conv`) and the uniqueness of `charFun`
(`MeasureTheory.Measure.ext_of_charFun`); the second clause is the general independence fact
`ProbabilityTheory.IndepFun.map_add_eq_map_conv_map` applied to the first.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix RealInnerProductSpace

namespace SqueezeSense

/-- Exponent bookkeeping: the `charFun` exponent of `N(m₁+m₂, V₁+V₂)` is the sum of the
exponents of `N(m₁,V₁)` and `N(m₂,V₂)`. -/
lemma charFun_exp_add {n : ℕ} (m₁ m₂ : EuclideanSpace ℝ (Fin n))
    (V₁ V₂ : Matrix (Fin n) (Fin n) ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    ⟪t, m₁ + m₂⟫ * Complex.I - t ⬝ᵥ (V₁ + V₂) *ᵥ t / 2 =
      (⟪t, m₁⟫ * Complex.I - t ⬝ᵥ V₁ *ᵥ t / 2) +
        (⟪t, m₂⟫ * Complex.I - t ⬝ᵥ V₂ *ᵥ t / 2) := by
  have h1 : ⟪t, m₁ + m₂⟫ = ⟪t, m₁⟫ + ⟪t, m₂⟫ := inner_add_right t m₁ m₂
  have h2 : t ⬝ᵥ (V₁ + V₂) *ᵥ t = t ⬝ᵥ V₁ *ᵥ t + t ⬝ᵥ V₂ *ᵥ t := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [h1, h2]
  push_cast
  ring

/-- The convolution of two multivariate Gaussians is the multivariate Gaussian whose mean is
the sum of the means and whose covariance matrix is the sum of the covariance matrices. -/
theorem conv_multivariateGaussian {n : ℕ} (m₁ m₂ : EuclideanSpace ℝ (Fin n))
    (V₁ V₂ : Matrix (Fin n) (Fin n) ℝ) (h₁ : V₁.PosSemidef) (h₂ : V₂.PosSemidef) :
    (multivariateGaussian m₁ V₁).conv (multivariateGaussian m₂ V₂) =
      multivariateGaussian (m₁ + m₂) (V₁ + V₂) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_conv, charFun_multivariateGaussian h₁, charFun_multivariateGaussian h₂,
    charFun_multivariateGaussian (h₁.add h₂), ← Complex.exp_add, charFun_exp_add]

end SqueezeSense

open SqueezeSense in
/-- **Lemma 5** (C5, C7): for positive semidefinite `V₁, V₂` and means `m₁, m₂ ∈ ℝⁿ`,
`N[m₁, V₁] ∗ N[m₂, V₂] = N[m₁ + m₂, V₁ + V₂]`; equivalently, the sum of independent
`r₁ ∼ N[m₁, V₁]` and `r₂ ∼ N[m₂, V₂]` has law `N[m₁ + m₂, V₁ + V₂]`. -/
theorem solution {n : ℕ} (m₁ m₂ : EuclideanSpace ℝ (Fin n)) (V₁ V₂ : Matrix (Fin n) (Fin n) ℝ)
    (h₁ : V₁.PosSemidef) (h₂ : V₂.PosSemidef) :
    (multivariateGaussian m₁ V₁).conv (multivariateGaussian m₂ V₂) =
        multivariateGaussian (m₁ + m₂) (V₁ + V₂) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (r₁ r₂ : Ω → EuclideanSpace ℝ (Fin n)), Measurable r₁ → Measurable r₂ →
        IndepFun r₁ r₂ P → P.map r₁ = multivariateGaussian m₁ V₁ →
        P.map r₂ = multivariateGaussian m₂ V₂ →
        P.map (fun ω => r₁ ω + r₂ ω) = multivariateGaussian (m₁ + m₂) (V₁ + V₂) := by
  have hconv := conv_multivariateGaussian m₁ m₂ V₁ V₂ h₁ h₂
  refine ⟨hconv, ?_⟩
  intro Ω _ P _ r₁ r₂ hr₁ hr₂ hindep hP₁ hP₂
  rw [show (fun ω => r₁ ω + r₂ ω) = r₁ + r₂ from rfl,
    IndepFun.map_add_eq_map_conv_map hr₁ hr₂ hindep, hP₁, hP₂]
  exact hconv

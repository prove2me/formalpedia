-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_weighted_conditional_exp_step
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T14:52:08.348138+00:00
-- url     : https://prove2.me/submissions/1cd326ec-16d4-4672-bc40-3267df53372f

import Theorems.hex_19.hex_5d.Thm_AvramDividend_Classical_levy_exponential_conditional_semigroup
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (θ : ℝ) (hθ : 0 ≤ θ)
    (W : Ω → ℝ) (hW : StronglyMeasurable[𝓕 s] W)
    (C : ℝ) (hC : ∀ᵐ w ∂P, ‖W w‖ ≤ C) :
    Integrable (fun w => W w*Real.exp (θ*X.X t w)) P ∧
    Integrable (fun w => W w*Real.exp (θ*X.X s w)) P ∧
    (∫ w, W w*Real.exp (θ*X.X t w) ∂P) =
      Real.exp (((t - s : ℝ≥0) : ℝ) * X.ψ θ) *
        (∫ w, W w*Real.exp (θ*X.X s w) ∂P) := by
  letI : IsProbabilityMeasure P := X.isProbability
  let f := fun w => Real.exp (θ*X.X t w)
  let g := fun w => Real.exp (θ*X.X s w)
  let a := Real.exp (((t - s : ℝ≥0) : ℝ) * X.ψ θ)
  have hf : Integrable f P := (X.laplace t θ hθ).1
  have hg : Integrable g P := (X.laplace s θ hθ).1
  have hWM : AEStronglyMeasurable W P := (hW.mono (𝓕.le s)).aestronglyMeasurable
  have hWf : Integrable (W*f) P := hf.bdd_mul hWM hC
  have hWg : Integrable (W*g) P := hg.bdd_mul hWM hC
  refine ⟨hWf,hWg,?_⟩
  have H := levy_exponential_conditional_semigroup X s t hst θ hθ
  have hLap : (∫ w, Real.exp (θ*X.X (t-s) w) ∂P) = a := (X.laplace (t-s) θ hθ).2
  rw [hLap] at H
  have hP := condExp_mul_of_stronglyMeasurable_left hW hWf hf
  have hEq : P[W*f | 𝓕 s] =ᵐ[P] fun w => a*(W w*g w) := by
    filter_upwards [hP,H] with w hw hw'
    change (P[W*f | 𝓕 s]) w = a * (W w * g w)
    change (P[W*f | 𝓕 s]) w = W w*(P[f | 𝓕 s]) w at hw
    rw [hw,hw']
    change W w*(g w*a)=a*(W w*g w)
    ring
  change (∫ w, (W*f) w ∂P) = a*(∫ w, (W*g) w ∂P)
  rw [← integral_condExp (𝓕.le s),integral_congr_ae hEq,integral_const_mul]
  rfl

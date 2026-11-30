-- Prove2me | solution 1 for LevyStochCalc.Driver.LevyDriver.integral_brownian_cell_mul_brownian_cell
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:28:31.747137+00:00
-- url     : https://prove2.me/submissions/66240e5e-1ed9-4942-9bff-017cc74dec2a

import Definitions.hex_00.hex_62.Def_LevyStochCalc_Driver_CellConditionalIsometry_F000
import Theorems.hex_92.hex_ae.Thm_LevyStochCalc_Brownian_Ito_stochasticIntegralBrownian_indicator_Ioc
import Theorems.hex_a7.hex_07.Thm_LevyStochCalc_Ito_SecondMoment_integral_mul_stochasticIntegralBrownian
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
namespace LevyStochCalc.Brownian.Ito
universe u
variable {Ω : Type u} [MeasurableSpace Ω]
end LevyStochCalc.Brownian.Ito
namespace LevyStochCalc.Driver
universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
namespace LevyDriver
open LevyStochCalc.Brownian.Ito (indIoc)
variable {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
section BrownianCell
variable {H K : Ω → ℝ → ℝ}
theorem _root_.solution
    (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ) {i : Fin d}
    (hHm : Measurable (Function.uncurry H))
    (hHp : Probability.ProgressivelyMeasurable ℱ H)
    (hHs : ∀ T : ℝ, 0 < T →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hKm : Measurable (Function.uncurry K))
    (hKp : Probability.ProgressivelyMeasurable ℱ K)
    (hKs : ∀ T : ℝ, 0 < T →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖K ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∫ ω, (Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs b ω
        - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs a ω)
      * (Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) K hKm hKp hKs b ω
        - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) K hKm hKp hKs a ω) ∂P
      = ∫ ω, ∫ s in Set.Ioc a b, H ω s * K ω s ∂volume ∂P := by
  have hb : (0 : ℝ) < b := ha.trans_lt hab
  have hHm' : Measurable (Function.uncurry fun ω s => indIoc Ω a b ω s * H ω s) :=
    Brownian.Ito.measurable_uncurry_indicator_Ioc_mul H hHm a b
  have hHp' : Probability.ProgressivelyMeasurable ℱ fun ω s => indIoc Ω a b ω s * H ω s :=
    Brownian.Ito.progressivelyMeasurable_indicator_Ioc_mul ℱ H hHp a b
  have hHq' : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖indIoc Ω a b ω s * H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ :=
    Brownian.Ito.lintegral_sq_indicator_Ioc_mul_lt_top (P := P) H hHs a b
  have hKm' : Measurable (Function.uncurry fun ω s => indIoc Ω a b ω s * K ω s) :=
    Brownian.Ito.measurable_uncurry_indicator_Ioc_mul K hKm a b
  have hKp' : Probability.ProgressivelyMeasurable ℱ fun ω s => indIoc Ω a b ω s * K ω s :=
    Brownian.Ito.progressivelyMeasurable_indicator_Ioc_mul ℱ K hKp a b
  have hKq' : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖indIoc Ω a b ω s * K ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ :=
    Brownian.Ito.lintegral_sq_indicator_Ioc_mul_lt_top (P := P) K hKs a b
  have hlocH : Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i)
        (fun ω s => indIoc Ω a b ω s * H ω s) hHm' hHp' hHq' b
      =ᵐ[P] fun ω =>
        Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs b ω
          - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs a ω := by
    have h := Brownian.Ito.stochasticIntegralBrownian_indicator_Ioc (D.W.W i) ℱ (hcoord i)
      H hHm hHp hHs ha hab hHm' hHp' hHq' hb
    rw [min_self, min_eq_left hab.le] at h
    exact h
  have hlocK : Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i)
        (fun ω s => indIoc Ω a b ω s * K ω s) hKm' hKp' hKq' b
      =ᵐ[P] fun ω =>
        Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) K hKm hKp hKs b ω
          - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) K hKm hKp hKs a ω := by
    have h := Brownian.Ito.stochasticIntegralBrownian_indicator_Ioc (D.W.W i) ℱ (hcoord i)
      K hKm hKp hKs ha hab hKm' hKp' hKq' hb
    rw [min_self, min_eq_left hab.le] at h
    exact h
  have hpol := Ito.SecondMoment.integral_mul_stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i)
    hHm' hHp' hHq' hKm' hKp' hKq' hb
  have hleft : ∫ ω,
      (Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs b ω
        - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs a ω)
      * (Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) K hKm hKp hKs b ω
        - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) K hKm hKp hKs a ω) ∂P
      = ∫ ω, Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i)
            (fun ω s => indIoc Ω a b ω s * H ω s) hHm' hHp' hHq' b ω
          * Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i)
            (fun ω s => indIoc Ω a b ω s * K ω s) hKm' hKp' hKq' b ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hlocH, hlocK] with ω e1 e2
    rw [e1, e2]
  rw [hleft, hpol]
  exact integral_congr_ae (Eventually.of_forall fun ω =>
    setIntegral_Icc_indIoc_mul_mul (H := H) (K := K) ha ω)
end BrownianCell
end LevyDriver
end LevyStochCalc.Driver

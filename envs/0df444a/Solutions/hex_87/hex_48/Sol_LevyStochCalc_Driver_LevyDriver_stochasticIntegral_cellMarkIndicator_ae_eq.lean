-- Prove2me | solution 1 for LevyStochCalc.Driver.LevyDriver.stochasticIntegral_cellMarkIndicator_ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:19:47.832028+00:00
-- url     : https://prove2.me/submissions/fd62ea2b-ea49-4cab-8cf4-eecd0a4c5b4d

import Definitions.hex_1d.hex_b0.Def_LevyStochCalc_Driver_CellConditionalIsometryPoisson_F001
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
namespace LevyStochCalc.Driver
universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
namespace LevyDriver
open LevyStochCalc.Brownian.Ito (indIoc)
variable {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
section CompensatedCell
variable {φ : Ω → ℝ → E → ℝ} {A : Set E}
theorem _root_.solution
    (hℱN : Poisson.IsPoissonFiltration D.N ℱ) (hA : MeasurableSet A) (hAν : ν A ≠ ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hm : Measurable fun p : Ω × ℝ × E => cellMarkIndicator Ω a b A p.1 p.2.1 p.2.2)
    (hp : Probability.MarkedProgressivelyMeasurable ℱ (cellMarkIndicator Ω a b A))
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖cellMarkIndicator Ω a b A ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) :
    Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (cellMarkIndicator Ω a b A) hm hp hq b
      =ᵐ[P] fun ω => D.N.compensated (Set.Ioc a b ×ˢ A) ω := by
  have hb : (0 : ℝ) < b := ha.trans_lt hab
  have hsub : Set.Ioc a b ×ˢ A ⊆ Set.Ioc (0 : ℝ) b ×ˢ A :=
    Set.prod_mono (Set.Ioc_subset_Ioc_left ha) Set.Subset.rfl
  have hpath := Poisson.Compensated.stochasticIntegral_ae_eq_pathwise D.N ℱ hℱN
    (cellMarkIndicator Ω a b A) hm hp hq hA
    (markedPredictable_cellMarkIndicator (ℱ := ℱ) ha hA hAν) hAν
    (fun ω s e he => cellMarkIndicator_eq_zero_of_notMem (a := a) (b := b) ω s he) hb
  refine hpath.trans (Eventually.of_forall fun ω => ?_)
  have hone : ∀ μ : Measure (ℝ × E), ∫ q in Set.Ioc (0 : ℝ) b ×ˢ A,
      cellMarkIndicator Ω a b A ω q.1 q.2 ∂μ = (μ (Set.Ioc a b ×ˢ A)).toReal := by
    intro μ
    have hfun : (fun q : ℝ × E => cellMarkIndicator Ω a b A ω q.1 q.2)
        = (Set.Ioc a b ×ˢ A).indicator fun _ => (1 : ℝ) := rfl
    rw [hfun, setIntegral_indicator (measurableSet_Ioc.prod hA), Set.inter_eq_right.mpr hsub,
      setIntegral_const]
    simp [MeasureTheory.measureReal_def]
  show (∫ q in Set.Ioc (0 : ℝ) b ×ˢ A, cellMarkIndicator Ω a b A ω q.1 q.2 ∂D.N.N ω)
      - ∫ q in Set.Ioc (0 : ℝ) b ×ˢ A, cellMarkIndicator Ω a b A ω q.1 q.2
          ∂Poisson.referenceIntensity ν
    = D.N.compensated (Set.Ioc a b ×ˢ A) ω
  rw [hone, hone]
  rfl
end CompensatedCell
end LevyDriver
end LevyStochCalc.Driver

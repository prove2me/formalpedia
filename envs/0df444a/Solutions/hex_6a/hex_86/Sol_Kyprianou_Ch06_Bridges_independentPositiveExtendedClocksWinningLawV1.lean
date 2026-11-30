-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.independentPositiveExtendedClocksWinningLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:03:26.054822+00:00
-- url     : https://prove2.me/submissions/01fd2df9-b3cd-49d2-a58f-045bf95c4166

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Independence.Basic
import Theorems.hex_3d.hex_4a.Thm_Kyprianou_Ch06_positiveRateClockRealExponentialLawV1
import Theorems.hex_83.hex_81.Thm_Kyprianou_Ch06_exponentialSurvivalFiniteAlmostSurely
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

/-- Two independent extended exponential clocks have no ties and their finite
winning event is evaluated by the product of the real exponential laws. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (f g : Omega → WithTop NNReal) (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (a b : Real) (ha : 0 < a) (hb : 0 < b)
    (hfa : ∀ t : NNReal, P {w | (t : WithTop NNReal) < f w} =
      ENNReal.ofReal (Real.exp (-(a * (t : Real)))))
    (hgb : ∀ t : NNReal, P {w | (t : WithTop NNReal) < g w} =
      ENNReal.ofReal (Real.exp (-(b * (t : Real)))))
    (hi : IndepFun f g P) :
    (∀ᵐ w ∂P, f w ≠ g w) ∧
    ∀ t : NNReal, P {w | (t : WithTop NNReal) < f w ∧ f w < g w} =
      (expMeasure a).prod (expMeasure b) {p : Real × Real | (t : Real) < p.1 ∧ p.1 < p.2} := by
  let r : WithTop NNReal → Real := fun x => (x.untopD (0 : NNReal) : NNReal)
  have hr : Measurable r := (measurable_id.untopD (0 : NNReal)).coe_nnreal_real
  have hfr := hr.comp_aemeasurable hf
  have hgr := hr.comp_aemeasurable hg
  have hmap := (hi.comp hr hr).map_prod_eq_prod_map_map hfr hgr
  change P.map (fun w => (r (f w), r (g w))) =
    (P.map (fun w => r (f w))).prod (P.map (fun w => r (g w))) at hmap
  dsimp only [r] at hmap
  rw [Kyprianou.Ch06.positiveRateClockRealExponentialLawV1 P f hf a ha hfa,
      Kyprianou.Ch06.positiveRateClockRealExponentialLawV1 P g hg b hb hgb] at hmap
  have hff : ∀ᵐ w ∂P, f w ≠ ⊤ := by
    rw [ae_iff]
    simpa only [not_not] using
      Kyprianou.Ch06.exponentialSurvivalFiniteAlmostSurely P f a ha hfa
  have hgf : ∀ᵐ w ∂P, g w ≠ ⊤ := by
    rw [ae_iff]
    simpa only [not_not] using
      Kyprianou.Ch06.exponentialSurvivalFiniteAlmostSurely P g b hb hgb
  have hdiag : MeasurableSet {p : Real × Real | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  let _ : IsProbabilityMeasure (expMeasure b) := isProbabilityMeasure_expMeasure hb
  have hzero : (expMeasure a).prod (expMeasure b) {p : Real × Real | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply hdiag]
    have he (x : Real) : Prod.mk x ⁻¹' {p : Real × Real | p.1 = p.2} = {x} := by
      ext y; simp [eq_comm]
    simp_rw [he]
    have hn (x : Real) : expMeasure b {x} = 0 := by
      change (volume.withDensity (gammaPDF 1 b)) {x} = 0
      exact withDensity_absolutelyContinuous _ _ (measure_singleton x)
    simp_rw [hn, lintegral_zero]
  have hp : AEMeasurable (fun w => (r (f w), r (g w))) P := hfr.prodMk hgr
  have hz : P {w | r (f w) = r (g w)} = 0 := by
    have hh := congrArg (fun mu : Measure (Real × Real) => mu {p | p.1 = p.2}) hmap
    rw [Measure.map_apply_of_aemeasurable hp hdiag, hzero] at hh
    exact hh
  refine ⟨?_, ?_⟩
  · rw [ae_iff]
    simpa only [not_not] using
      measure_mono_null (show {w | f w = g w} ⊆ {w | r (f w) = r (g w)} from
        fun w hw => congrArg r hw) hz
  · intro t
    let U : Set (Real × Real) := {p | (t : Real) < p.1 ∧ p.1 < p.2}
    have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
    calc
      _ = P ((fun w => (r (f w), r (g w))) ⁻¹' U) := by
        apply measure_congr
        filter_upwards [hff, hgf] with w hwf hwg
        obtain ⟨x,hx⟩ := WithTop.ne_top_iff_exists.mp hwf
        obtain ⟨y,hy⟩ := WithTop.ne_top_iff_exists.mp hwg
        apply propext
        change ((t : WithTop NNReal) < f w ∧ f w < g w) ↔
          ((t : Real) < r (f w) ∧ r (f w) < r (g w))
        rw [← hx, ← hy]
        simp only [r, WithTop.untopD_coe, WithTop.coe_lt_coe, NNReal.coe_lt_coe]
      _ = _ := by rw [← Measure.map_apply_of_aemeasurable hp hU, hmap]

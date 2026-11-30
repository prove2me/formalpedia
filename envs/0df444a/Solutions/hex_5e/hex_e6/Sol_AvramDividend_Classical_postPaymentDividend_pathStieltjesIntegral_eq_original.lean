-- Prove2me | solution 1 for AvramDividend.Classical.postPaymentDividend_pathStieltjesIntegral_eq_original
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T16:35:15.020932+00:00
-- url     : https://prove2.me/submissions/9f372f01-2d82-400f-a84b-b9da2d20967f

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_7b.hex_10.Def_StochLean_Analysis_PathVariation_StieltjesIntegral_F000
import Theorems.hex_81.hex_20.Thm_AvramDividend_Classical_postPaymentDividend_stieltjes_components_eq_dividendMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set StochLean
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy F D) (ω : Ω)
    (f : ℝ → ℝ) (hf : Measurable f) (t : ℝ≥0)
    (hv : LocallyBoundedVariationOn (fun s => rightLimit D s ω) univ)
    (hr : ∀ s : ℝ≥0, ContinuousWithinAt (fun u => rightLimit D u ω) (Ici s) s) :
    pathStieltjesIntegral (fun s => rightLimit D s ω) hv hr
      (fun s => f (s : ℝ)) t =
      f 0 * rightLimit D 0 ω + ∫ r in Ioc (0 : ℝ) (t : ℝ), f r ∂dividendMeasure D ω := by
  let z : ℝ≥0 → ℝ := fun s => rightLimit D s ω
  obtain ⟨hv', hr', hpos, hneg⟩ :=
    postPaymentDividend_stieltjes_components_eq_dividendMeasure D hD ω
  change Measure.map (fun s : ℝ≥0 => (s : ℝ))
    ((positiveVariationStieltjes z hv hr).measure.restrict (Ioi 0)) =
    (dividendMeasure D ω).restrict (Ioi 0) at hpos
  change (negativeVariationStieltjes z hv hr).measure = 0 at hneg
  have hpre : (fun s : ℝ≥0 => (s : ℝ)) ⁻¹' Ioc (0 : ℝ) (t : ℝ) =
      Ioc (0 : ℝ≥0) t := by
    ext s
    simp only [mem_preimage, mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe]
  have hm := congrArg (fun μ : Measure ℝ => μ.restrict (Ioc (0 : ℝ) (t : ℝ))) hpos
  change ((Measure.map (fun s : ℝ≥0 => (s : ℝ))
    ((positiveVariationStieltjes z hv hr).measure.restrict (Ioi 0))).restrict
      (Ioc (0 : ℝ) (t : ℝ))) = ((dividendMeasure D ω).restrict (Ioi 0)).restrict
      (Ioc (0 : ℝ) (t : ℝ)) at hm
  rw [Measure.restrict_map measurable_coe_nnreal_real measurableSet_Ioc, hpre,
    Measure.restrict_restrict_of_subset (show Ioc (0 : ℝ≥0) t ⊆ Ioi 0 from
      fun _ hs => hs.1),
    Measure.restrict_restrict_of_subset (show Ioc (0 : ℝ) (t : ℝ) ⊆ Ioi 0 from
      fun _ hs => hs.1)] at hm
  have hi := integral_map_of_stronglyMeasurable
    (μ := (positiveVariationStieltjes z hv hr).measure.restrict (Ioc 0 t))
    measurable_coe_nnreal_real hf.stronglyMeasurable
  rw [hm] at hi
  change pathStieltjesIntegral z hv hr (fun s => f (s : ℝ)) t = _
  simp only [pathStieltjesIntegral, pathStieltjesIncrementIntegral, hneg,
    Measure.restrict_zero, integral_zero_measure, sub_zero, NNReal.coe_zero]
  rw [← hi]

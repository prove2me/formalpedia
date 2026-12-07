-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.grey_tail_finite_above_largest_root
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:01:26.957139+00:00
-- url     : https://prove2.me/submissions/46cbce72-61c9-4fe6-82a0-56fa0fa5a26b

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (GreyAtInfinity inversePositiveMechanism)

theorem solution (T : Mechanism.Parameters) (r a : ℝ) (ha : r < a)
    (hψ : Continuous (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)))
    (hp : ∀ v > r, 0 < Mechanism.psi T (Real.toNNReal v)) (hG : GreyAtInfinity T) :
    (∫⁻ v in Ici a, inversePositiveMechanism T (Real.toNNReal v) ∂(volume : Measure ℝ)) < ⊤ := by
  obtain ⟨A,_,hA⟩ := hG
  let g := fun v : ℝ => inversePositiveMechanism T (Real.toNNReal v)
  let f := fun v : ℝ => (Mechanism.psi T (Real.toNNReal v))⁻¹
  have hsub : Ici a ⊆ Icc a (A : ℝ) ∪ Ici (A : ℝ) := by
    intro v hv
    by_cases h : (A : ℝ) ≤ v
    · exact Or.inr h
    · exact Or.inl ⟨hv,le_of_not_ge h⟩
  have hc : ContinuousOn f (Icc a (A : ℝ)) :=
    hψ.continuousOn.inv₀ fun v hv => (hp v (ha.trans_le hv.1)).ne'
  have hi : IntegrableOn f (Icc a (A : ℝ)) := hc.integrableOn_compact isCompact_Icc
  have hFin : (∫⁻ v in Icc a (A : ℝ), g v ∂volume) < ⊤ := by
    have he : (∫⁻ v in Icc a (A : ℝ), g v ∂volume) =
        ∫⁻ v in Icc a (A : ℝ), ENNReal.ofReal (f v) ∂volume := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro v hv
      simp [g,f,inversePositiveMechanism,(hp v (ha.trans_le hv.1)).not_ge,one_div]
    rw [he]
    have hn : 0 ≤ᵐ[volume.restrict (Icc a (A : ℝ))] f := by
      filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc a (A : ℝ)))] with v hv
      exact inv_nonneg.mpr (hp v (ha.trans_le hv.1)).le
    exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable hn).mpr hi)
  exact ((lintegral_mono_set hsub).trans (lintegral_union_le g _ _)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hFin,hA⟩)

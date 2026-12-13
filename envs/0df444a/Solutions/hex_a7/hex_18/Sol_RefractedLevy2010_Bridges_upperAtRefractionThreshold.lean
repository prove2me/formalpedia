-- Prove2me | solution 1 for RefractedLevy2010.Bridges.upperAtRefractionThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:50:14.3592+00:00
-- url     : https://prove2.me/submissions/24f90190-ac80-4a4f-8bae-212bb61c8c79

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_02.hex_46.Thm_RefractedLevy2010_Bridges_refractedBeforeThreshold

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (hδ : 0 ≤ δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ᵐ ω ∂P, upper U b ω = upper (baseProcess X x) b ω := by
  filter_upwards [hU.2.2,RefractedLevy2010.Bridges.refractedBeforeThreshold X δ b x U hU]
    with ω he hpre
  have hbelow (t : ℝ≥0) : U t ω ≤ baseProcess X x t ω := by
    have hn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), if b < U s.toNNReal ω then (1 : ℝ) else 0 :=
      intervalIntegral.integral_nonneg t.coe_nonneg (fun s _ => by split_ifs <;> norm_num)
    rw [he t,baseProcess]
    exact sub_le_self _ (mul_nonneg hδ hn)
  apply le_antisymm
  · apply le_iInf
    intro t
    apply le_iInf
    intro ht
    by_contra! hf
    have hu : U t ω = x + X.X t ω := hpre t hf.le
    have hU' : b < U t ω := by simpa [hu,baseProcess] using ht.2
    have hclock : upper U b ω ≤ (t : ℝ≥0∞) :=
      (iInf_le _ t).trans (iInf_le _ ⟨ht.1,hU'⟩)
    exact hf.not_ge hclock
  · apply le_iInf
    intro t
    apply le_iInf
    intro ht
    exact (iInf_le _ t).trans (iInf_le _ ⟨ht.1,ht.2.trans_le (hbelow t)⟩)

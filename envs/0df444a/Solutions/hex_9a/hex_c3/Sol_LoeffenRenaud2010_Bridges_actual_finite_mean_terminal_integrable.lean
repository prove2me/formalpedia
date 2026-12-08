-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_finite_mean_terminal_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T14:50:54.243806+00:00
-- url     : https://prove2.me/submissions/382e8a7c-3c53-4126-bb52-d31ea17dd64a

import Theorems.hex_b7.hex_c4.Thm_LoeffenRenaud2010_Bridges_actual_terminal_measurable
import Theorems.hex_ad.hex_8b.Thm_LoeffenRenaud2010_Bridges_actual_terminal_nonpositive
import Theorems.hex_5b.hex_a2.Thm_LoeffenRenaud2010_Bridges_actual_zero_ruin_initial_liquidation
import Theorems.hex_f5.hex_71.Thm_LoeffenRenaud2010_Bridges_actual_avram_deficit_integrable_envelope
import Theorems.hex_52.hex_3e.Thm_LoeffenRenaud2010_Bridges_affine_terminal_integral_split
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x S K : ℝ) (hq : 0 < q) (hx : 0 ≤ x)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (D : ℝ≥0 → Ω → ℝ)
    (hD : LoeffenRenaud2010.admissible X x D) :
    Integrable (LoeffenRenaud2010.discountedTerminal X q x S K D) P := by
  obtain ⟨E,hE,hAe⟩ := LoeffenRenaud2010.Bridges.actual_avram_deficit_integrable_envelope X q hq hm
  let Z := LoeffenRenaud2010.discountedTerminal X q x 0 1 D
  have hZm := LoeffenRenaud2010.Bridges.actual_terminal_measurable X q x 0 1 D hD.1.1
  have hZi : Integrable Z P := by
    refine hE.mono' hZm.aestronglyMeasurable ?_
    filter_upwards [hAe] with w hw
    exact (hw.2 x D hD
      (fun hr => LoeffenRenaud2010.Bridges.actual_terminal_nonpositive X x D hD.1.1 w hr)
      (fun hr => (LoeffenRenaud2010.Bridges.actual_zero_ruin_initial_liquidation X x hx D hD.1 w hr).2)).2
  exact (LoeffenRenaud2010.Bridges.affine_terminal_integral_split X q x S K hq.le D
    (AvramDividend.Classical.ruinTime_measurable X x D hD.1.1) hZi).1

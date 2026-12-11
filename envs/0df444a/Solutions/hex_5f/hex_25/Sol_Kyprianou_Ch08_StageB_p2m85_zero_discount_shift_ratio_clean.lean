-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m85_zero_discount_shift_ratio_clean
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T15:19:53.739954+00:00
-- url     : https://prove2.me/submissions/509a7d37-156c-4712-9d87-8306069d6bc0

--
-- CLEAN RE-PUBLICATION (campaign round 59, route B6).
-- Original card   : Kyprianou.Ch08.StageB.p2m85_zero_discount_shift_ratio
-- Original proof   : submission 6a2016f9-1a7b-4da1-b1ae-25a53f579032 by WillR (2026-11-24T18:46:16.466726+00:00)
-- Same statement, same mathematics.  The only change: the historical
-- decomposition rows that carried the false-as-typed children are not
-- reproduced, and every replaced child is referred to by its clean name.
-- Attribution: the proof above is the work of WillR.
--

import Mathlib
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_5d.hex_b4.Thm_Kyprianou_Ch08_StageB_source_result8_2_v2_clean
import Theorems.hex_0a.hex_14.Thm_Kyprianou_Ch08_StageB_p2m85_height_tail_shift_integral
import Theorems.hex_74.hex_a2.Thm_Kyprianou_Ch08_StageB_p2m85_excursion_quotient
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB ProbabilityTheory

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (x : ℝ) :
    Tendsto (fun a : ℝ => W 0 (a-x) / W 0 a)
      atTop (𝓝 (Real.exp (-Phi ψ 0 * x))) := by
  obtain ⟨n, hn, hr, _, _⟩ := source_result8_2_v2_clean Ω P D ψ W hψ hW 0 le_rfl
  have hf := (hn.2 1 1 zero_lt_one zero_lt_one).1
  have ht := p2m85_height_tail_shift_integral n hf x
  have he := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := -Phi ψ 0*x)).sub ht)
  simp only [sub_zero] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop (max 1 (x+1))] with a ha
  have hA : 0 < a := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ha)
  have hB : 0 < a-x := by linarith [le_max_right (1:ℝ) (x+1)]
  exact p2m85_excursion_quotient ψ (W 0) n hr a x hA hB

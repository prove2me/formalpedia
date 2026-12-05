-- Prove2me | solution 1 for Kyprianou.Ch06.realLevyProcess_div_const
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:32:01.534756+00:00
-- url     : https://prove2.me/submissions/7ab8939c-88e9-4455-a5f6-bf32aaec9db0

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

open Kyprianou.Ch06

/-- Division of a real Lévy path by a deterministic spatial scale
preserves every clause of the Chapter 6 Lévy predicate. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsRealLevyProcess P X) (a : ℝ) :
    IsRealLevyProcess P (fun t ω => X t ω / a) := by
  obtain ⟨hm, hz, hs, hi, hc⟩ := hX
  refine ⟨fun t => (hm t).div_const a, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hz] with ω hω
    exact hω ▸ zero_div a
  · intro s t
    have hf : Measurable (fun y : ℝ => y / a) := by fun_prop
    have h := congrArg (Measure.map (fun y : ℝ => y / a)) (hs s t)
    have hInc : Measurable (fun ω => X (s + t) ω - X s ω) := (hm (s + t)).sub (hm s)
    rw [Measure.map_map hf hInc, Measure.map_map hf (hm t)] at h
    simpa only [Function.comp_def, sub_div] using h
  · intro n times ht B hB
    let C (i : Fin n) : Set ℝ := (fun y : ℝ => y / a) ⁻¹' B i
    have hf : Measurable (fun y : ℝ => y / a) := by fun_prop
    simpa only [C, mem_preimage, sub_div] using hi n times ht C (fun i => hf (hB i))
  · filter_upwards [hc] with ω hω
    intro t
    refine ⟨(hω t).1.div_const a, ?_⟩
    rcases (hω t).2 with ht | ⟨z, hz⟩
    · exact Or.inl ht
    · exact Or.inr ⟨z / a, hz.div_const a⟩

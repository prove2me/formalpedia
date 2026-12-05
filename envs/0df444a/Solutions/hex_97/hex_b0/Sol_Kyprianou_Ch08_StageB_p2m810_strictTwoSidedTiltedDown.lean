-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_strictTwoSidedTiltedDown
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:46:57.872698+00:00
-- url     : https://prove2.me/submissions/12c9db71-ce03-4b93-ab77-ca4bdb53fa72

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_bd.hex_0c.Thm_Kyprianou_Ch08_StageB_realIntegralDescendsFromCompletionV1
import Theorems.hex_cc.hex_2d.Thm_Kyprianou_Ch08_StageB_source_full_moment_exponent_completion_transfer
import Theorems.hex_e3.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_tilted_cycle_on_complete_source

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution : StrictTwoSidedTiltedDownObligation := by
  intro Ω m P iP D ψ W hψ hW q θ r b hq hb hr hrb hθ G
  letI : IsProbabilityMeasure P.completion := ⟨by
    change P (Set.univ : Set Ω) = 1
    exact measure_univ⟩
  obtain ⟨Dc,hX,_,_⟩ := sourceSNModelCompletionV1 Ω P D
  obtain ⟨hψc,hθc⟩ := source_full_moment_exponent_completion_transfer Ω P D ψ hψ θ hθ Dc hX
  have hh := strict_tilted_cycle_on_complete_source (NullMeasurableSpace Ω P) P.completion
    Dc ψ W hψc hW q θ r b hq hb hr hrb hθc
  rw [hX] at hh
  obtain ⟨hi,he⟩ := hh
  obtain ⟨hi',he'⟩ := realIntegralDescendsFromCompletionV1 P
    (strictDownTiltedCyclePayoff D.X q θ r b) hi
  exact ⟨hi',he'.symm.trans he⟩

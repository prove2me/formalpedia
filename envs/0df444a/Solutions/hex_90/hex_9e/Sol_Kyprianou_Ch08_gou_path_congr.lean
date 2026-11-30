-- Prove2me | solution 1 for Kyprianou.Ch08.gou_path_congr
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T15:21:12.778391+00:00
-- url     : https://prove2.me/submissions/0e2ab40a-b309-43fa-9270-6eb992a578e8

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M N : Kyprianou.Ch08.GOUInput Ω P} {y : ℝ} {t : ℝ≥0} {ω : Ω}
    (hmr : M.meanReversion = N.meanReversion)
    (hω : ∀ s, M.stochasticIntegral s ω = N.stochasticIntegral s ω),
    Kyprianou.Ch08.GOUPath M y t ω = Kyprianou.Ch08.GOUPath N y t ω := by
  intro Ω _ P _ M N y t ω hmr hω
  unfold Kyprianou.Ch08.GOUPath
  rw [hmr, hω t]

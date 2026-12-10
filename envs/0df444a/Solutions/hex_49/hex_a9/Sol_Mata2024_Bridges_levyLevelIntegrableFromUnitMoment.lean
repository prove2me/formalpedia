-- Prove2me | solution 1 for Mata2024.Bridges.levyLevelIntegrableFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:15:27.48353+00:00
-- url     : https://prove2.me/submissions/02f353fe-d17a-4b5e-801f-6270da9d652e

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_23.hex_df.Thm_Mata2024_Bridges_finiteExtremaFromUnitMoment
import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
import Theorems.hex_84.hex_00.Thm_Noba2021_Bridges_compactPathSupUnitBound
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (t : ℝ≥0) : Integrable (M.X t) P := by
  have hX := Noba2021.Bridges.realLevyLawAdapter M
  have hsup := Mata2024.Bridges.finiteExtremaFromUnitMoment P F M hM t
  have he := Kyprianou.Ch07.Bridges.unitOscillationBoundsCadlag P M.X hX
  obtain ⟨n,hn⟩ := exists_nat_ge t
  have hn' : t ≤ (n + 1 : ℝ≥0) := hn.trans (le_add_of_nonneg_right (by positivity))
  refine hsup.mono' (hX.1 t).aestronglyMeasurable ?_
  filter_upwards [he] with ω ho
  have hp := Noba2021.Bridges.compactPathSupUnitBound (fun t => M.X t ω)
    (fun j => Kyprianou.Ch07.maximalUnitIncrement M.X j ω)
    (congrFun M.levy.start_zero ω) ho n t hn'
  rw [Real.norm_eq_abs]
  exact le_csSup hp.1 ⟨t,⟨bot_le,le_rfl⟩,rfl⟩

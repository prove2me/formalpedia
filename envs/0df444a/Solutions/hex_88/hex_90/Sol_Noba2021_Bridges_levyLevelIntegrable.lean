-- Prove2me | solution 1 for Noba2021.Bridges.levyLevelIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:35:59.116238+00:00
-- url     : https://prove2.me/submissions/6898bab9-68c1-44ff-9427-154027cb8177

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0b.hex_38.Thm_Noba2021_finite_extrema
import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
import Theorems.hex_84.hex_00.Thm_Noba2021_Bridges_compactPathSupUnitBound
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (t : ℝ≥0) : Integrable (M.X t) P := by
  have hX := Noba2021.Bridges.realLevyLawAdapter M
  have hsup := Noba2021.finite_extrema P F M hM t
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

-- Prove2me | solution 2 for Makespan3.history_optimal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:13:24.422922+00:00
-- url     : https://prove2.me/submissions/50bd85ef-7e74-4cf4-ab4b-1e198b541734
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Definitions.hex_99.hex_97.Def_Makespan3
import Theorems.hex_62.hex_76.Thm_Makespan3_history_rootV_unique
import Theorems.hex_82.hex_76.Thm_Makespan3_history_lstar_bounds
import Theorems.hex_f5.hex_73.Thm_Makespan3_history_forcedLower_all
import Theorems.hex_f1.hex_b0.Thm_Makespan3_history_strictBound_forces
import Theorems.hex_50.hex_1a.Thm_Makespan3_history_strictBound_upper
set_option autoImplicit false
open Makespan3

theorem solution : Makespan3.HistoryOptimal := by
  refine ⟨Makespan3.history_rootV_unique, fun v hv => ⟨Makespan3.history_lstar_bounds v hv,
    fun A L hAL => Makespan3.history_forcedLower_all v hv A L hAL,
    fun A L hAL hs => Makespan3.history_strictBound_forces v hv A L hAL hs, ?_⟩⟩
  intro L h1 h2
  refine ⟨Makespan3.history_strictBound_upper v L hv h1 h2, ?_⟩
  have hb := (Makespan3.history_lstar_bounds v hv).2
  have hv1 := hv.1
  have hv2 := hv.2.1
  exact Makespan3.history_forcedLower_all v hv _ L
    ⟨(by linarith), (by linarith), (by nlinarith)⟩

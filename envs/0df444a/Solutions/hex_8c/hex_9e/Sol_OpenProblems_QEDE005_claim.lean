-- Prove2me | solution 1 for OpenProblems.QEDE005.claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-29T01:51:13.814864+00:00
-- url     : https://prove2.me/submissions/18e3d933-6025-429b-8de6-32b04a838165
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_c0.hex_15.Def_QED_E005
import Theorems.hex_e9.hex_94.Thm_OpenProblems_QEDE005_lamP_lt_lamP
import Theorems.hex_78.hex_b4.Thm_OpenProblems_QEDE005_lambda1_U_tendsto
import Theorems.hex_25.hex_4c.Thm_OpenProblems_QEDE005_volume_U_tendsto

open Filter
open scoped Topology

/-- QED-E005: the area-normalised first Dirichlet eigenvalue of the superellipse is
strictly increasing on `[2, ∞)` and tends to `2π²`. -/
theorem solution : OpenProblems.QEDE005.Claim := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq hpq
    exact OpenProblems.QEDE005.lamP_lt_lamP hp hpq
  · have hprod :=
      OpenProblems.QEDE005.lambda1_U_tendsto.mul OpenProblems.QEDE005.volume_U_tendsto
    have hconst : Real.pi ^ 2 / 2 * 4 = 2 * Real.pi ^ 2 := by ring
    change Filter.Tendsto
      (fun p : ℝ => OpenProblems.QEDE005.lambda1 (OpenProblems.QEDE005.U p) *
        (MeasureTheory.volume (OpenProblems.QEDE005.U p)).toReal)
      Filter.atTop (nhds (2 * Real.pi ^ 2))
    simpa [hconst] using hprod

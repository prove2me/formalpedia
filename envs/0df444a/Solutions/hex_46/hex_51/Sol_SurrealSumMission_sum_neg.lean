-- Prove2me | solution 1 for SurrealSumMission_sum_neg
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-01T20:33:58.395683+00:00
-- url     : https://prove2.me/submissions/8487c01f-734d-400b-a2ea-b29bfdecbf37

import Mathlib
import Mathlib.SetTheory.Ordinal.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp
import Definitions.hex_54.hex_79.Def_SurrealSumMission_GeneticFunction
import Definitions.hex_04.hex_17.Def_SurrealSumMission_OrdinalLike

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem solution (S : SurrealSumMission_SumOp F) (f : ℕ → F) :
    S.S (fun n => - f n) = - S.S f := by
  simpa using S.scale (-1 : F) f


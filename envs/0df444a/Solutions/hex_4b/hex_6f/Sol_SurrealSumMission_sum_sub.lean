-- Prove2me | solution 1 for SurrealSumMission_sum_sub
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-01T20:33:59.076564+00:00
-- url     : https://prove2.me/submissions/98207212-d729-4d29-9457-db398ff60bb8

import Mathlib
import Mathlib.SetTheory.Ordinal.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp
import Definitions.hex_54.hex_79.Def_SurrealSumMission_GeneticFunction
import Definitions.hex_04.hex_17.Def_SurrealSumMission_OrdinalLike

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem solution (S : SurrealSumMission_SumOp F) (f g : ℕ → F) :
    S.S (fun n => f n - g n) = S.S f - S.S g := by
  have hneg : S.S (fun n => -g n) = -S.S g := by
    simpa using S.scale (-1 : F) g
  rw [show (fun n => f n - g n) = (fun n => f n + (-g n)) by funext n; abel,
      S.add, hneg, sub_eq_add_neg]


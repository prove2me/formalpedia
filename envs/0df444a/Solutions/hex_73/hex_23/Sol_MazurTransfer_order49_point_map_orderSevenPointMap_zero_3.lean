-- Prove2me | solution 3 for MazurTransfer.order49_point_map_orderSevenPointMap_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:47:16.500747+00:00
-- url     : https://prove2.me/submissions/8601d8f8-27da-49d1-a6f4-7efa15b9753f

import Mathlib
import Definitions.hex_a0.hex_f3.Def_MazurTransfer_Order49DirectArithmeticData
import Definitions.hex_ee.hex_35.Def_MazurTransfer_Order49SelectionEvaluationData
import Definitions.hex_46.hex_4c.Def_MazurTransfer_Order49SevenIsogenyPointConstructors
open Polynomial
theorem solution (d : ℚ) [(MazurTorsion.Kubert.orderSevenFamily d).IsElliptic] :
    MazurTorsion.Kubert.orderSevenPointMap d 0 = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold MazurTorsion.Kubert.orderSevenPointMap; first | rfl | simp_all | ring | omega | grind | aesop)

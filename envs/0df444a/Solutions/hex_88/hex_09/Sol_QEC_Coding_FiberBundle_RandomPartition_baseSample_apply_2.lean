-- Prove2me | solution 2 for QEC.Coding.FiberBundle.RandomPartition.baseSample_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.232226+00:00
-- url     : https://prove2.me/submissions/c525ccf4-a835-40ef-b809-062c8432114c

import Definitions.hex_a1.hex_f7.Def_QEC_Coding_FiberBundle_TwistGraphSpectrumProbability
import Definitions.hex_e2.hex_e1.Def_QEC_Coding_FiberBundle_RandomBase_Rank
import Definitions.hex_1c.hex_db.Def_QEC_Coding_FiberBundle_RandomBase_Distance
import Definitions.hex_99.hex_c4.Def_QEC_Coding_FiberBundle_RandomBase_ExpansionProbability
import Mathlib.Probability.Independence.Integration
import Definitions.hex_3b.hex_1a.Def_QEC_Coding_FiberBundle_PartitionedChecksProbability
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle QEC.Coding.FiberBundle.RandomPartition
open scoped BigOperators
open MeasureTheory
theorem solution
    {r : Nat} (sample : Sample r)
    (a : Fin (3 * r)) (b : Fin (4 * r)) :
    baseSample sample (a, b) = sample a b false := by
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
  | (try unfold baseSample; try unfold sample; try unfold false; first | rfl | simp_all | ring | omega | grind | aesop)

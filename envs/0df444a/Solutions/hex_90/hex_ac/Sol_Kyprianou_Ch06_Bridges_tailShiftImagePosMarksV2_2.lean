-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailShiftImagePosMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:14:06.277974+00:00
-- url     : https://prove2.me/submissions/b7acb24f-151d-4c84-8de8-9b5611a75401

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section
theorem solution
    (s : NNReal) :
    (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) '' {a | s < a.1} ⊆
    {b : NNReal × ExcursionMarkV2 | 0 < b.1} := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold ExcursionMarkV2; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)

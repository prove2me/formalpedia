-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.priorMapEmptyEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:32:05.695328+00:00
-- url     : https://prove2.me/submissions/00d27a78-ee45-40e2-9a9a-e3ecdb37fc55

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ∅ = 0) := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
  | (try unfold ExcursionMarkV2; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)

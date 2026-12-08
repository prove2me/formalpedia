-- Prove2me | solution 2 for Aggmetrics.DataStream.natAbs_sub_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:03:48.450085+00:00
-- url     : https://prove2.me/submissions/4a5ed9e9-3a0b-4257-80dd-e532568a3601

import Definitions.hex_1b.hex_b2.Def_Aggmetrics_DataStreamDelay
import Definitions.hex_45.hex_7f.Def_Aggmetrics_DataStreamAutocorr
set_option autoImplicit true
open Finset ProbabilityTheory MeasureTheory Filter Topology
open Aggmetrics Aggmetrics.DataStream
theorem solution {i t : ℕ} (h : i < t) : Int.natAbs ((i : ℤ) - (t : ℤ)) = t - i := by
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

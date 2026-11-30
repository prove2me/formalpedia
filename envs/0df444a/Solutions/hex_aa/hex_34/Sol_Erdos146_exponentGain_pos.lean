-- Prove2me | solution 1 for Erdos146.exponentGain_pos
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-08-04T05:11:01.016612+00:00
-- url     : https://prove2.me/submissions/05e97906-7891-4664-a82d-6155567da72a

import Definitions.hex_f1.hex_3e.Def_erdos146_core2
import Mathlib.Analysis.RCLike.Basic
import Theorems.hex_c0.hex_ba.Thm_Erdos146_midpointBeta_lt_one

open Erdos146
open Filter Finset SimpleGraph
open scoped Topology

theorem solution : 0 < exponentGain := by
  unfold exponentGain
  exact div_pos certifiedWindowWidth_pos
    (mul_pos (by norm_num) (sub_pos.mpr midpointBeta_lt_one))

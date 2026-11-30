-- Prove2me | solution 1 for mid_point_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:09:25.122477+00:00
-- url     : https://prove2.me/submissions/d655b081-c788-4d23-ac47-1dc5ad1f52c6

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma

set_option autoImplicit true
universe u
open scoped unitInterval
theorem _root_.solution {i n : ℕ} (hn : n > 0) :
    (2 * i + 1 : ℝ)/(2 * n : ℝ) ∈ Set.Icc ((i:ℝ)/(n:ℝ)) ((i+1:ℝ)/(n:ℝ)) := by
  constructor <;>
  refine' (div_le_div_iff₀ (by positivity) (by positivity)).mpr _ <;>
  linarith [show (n : ℝ) > 0 by exact Nat.cast_pos.mpr hn]

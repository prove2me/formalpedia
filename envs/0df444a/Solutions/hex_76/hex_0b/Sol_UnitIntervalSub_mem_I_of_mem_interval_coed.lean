-- Prove2me | solution 1 for UnitIntervalSub.mem_I_of_mem_interval_coed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:09:41.389975+00:00
-- url     : https://prove2.me/submissions/3fc4332d-c204-4e07-8e64-9ebac4066fc4

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma

set_option autoImplicit true
universe u
open scoped unitInterval
open UnitIntervalSub
open Set
namespace UnitIntervalSub
theorem _root_.solution {t : ℝ} {n i : ℕ} (hi : i < n.succ) (h : t ∈ Icc ((i:ℝ)/(↑n+1)) ((↑i+1)/(↑n+1))) :
    t ∈ I := by
  apply mem_I_of_mem_interval hi
  convert h <;> exact Nat.cast_succ _
end UnitIntervalSub

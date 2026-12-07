-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reflected_shift_remains_right_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:22:59.979558+00:00
-- url     : https://prove2.me/submissions/7ff1b06e-5b51-4407-adfb-cab0b57882f2

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter
open scoped NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution (f : Time → ℝ)
    (hR : ∀ s, ContinuousWithinAt f (Ici s) s) (a r : Time) :
    ContinuousWithinAt (fun t => f a - f (a+t)) (Ici r) r := by
  have ha : Tendsto (fun s : Time => a+s) (𝓝[≥] r) (𝓝[≥] (a+r)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact tendsto_const_nhds.add nhdsWithin_le_nhds
    · exact Filter.mem_of_superset self_mem_nhdsWithin (fun s hs => add_le_add (le_refl a) hs)
  exact tendsto_const_nhds.sub
    ((show Tendsto f (𝓝[≥] (a+r)) (𝓝 (f (a+r))) from hR (a+r)).comp ha)

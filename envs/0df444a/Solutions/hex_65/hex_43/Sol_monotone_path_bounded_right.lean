-- Prove2me | solution 1 for monotone_path_bounded_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:08:00.738131+00:00
-- url     : https://prove2.me/submissions/7a1e50a8-4b19-4366-aa84-28bb8168ce1f

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Basic
import Definitions.hex_60.hex_38.Def_Lean4_monotone_path

set_option autoImplicit true
open scoped unitInterval
theorem _root_.solution {α : Type*} {x y : α} [TopologicalSpace α] [Preorder α]
  {γ : Path x y} (hγ : Monotone γ) (t : I) : γ t ≤ y :=
  calc
    γ t ≤ γ 1 := hγ (Subtype.coe_le_coe.mp (unitInterval.le_one t))
    _ = y := γ.target

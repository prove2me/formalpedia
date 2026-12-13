-- Prove2me | solution 1 for Erdos910.Rudin.Plane.closure_diff_carrier
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:41:22.402051+00:00
-- url     : https://prove2.me/submissions/5ea2d2ea-6c4a-4cfa-b949-0c3abaecfd97

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product
import Theorems.hex_1b.hex_e3.Thm_Erdos910_Rudin_Plane_frontier_carrier
import Theorems.hex_db.hex_c8.Thm_Erdos910_Rudin_Plane_end0_eq
import Theorems.hex_c4.hex_a1.Thm_Erdos910_Rudin_Plane_end1_eq

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution (U : Section Q) : closure U.carrier \ U.carrier = U.ends := by
  ext p
  rw [frontier_carrier, RudinSeq.Section.ends, mem_union, end0_eq, end1_eq]
  constructor
  · rintro ⟨x, y, hx | hx, hy, rfl⟩
    · exact Or.inl ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    · exact Or.inr ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  · rintro (⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩)
    · exact ⟨x, y, Or.inl hx, hy, rfl⟩
    · exact ⟨x, y, Or.inr hx, hy, rfl⟩

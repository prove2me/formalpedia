-- Prove2me | solution 1 for Gleason.parallelSup_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:56:50.483263+00:00
-- url     : https://prove2.me/submissions/fb00f87e-9550-47bc-9f2b-1ff73cd8d0f0

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_a6.hex_a0.Thm_Gleason_parallelValues_zero

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}
namespace Gleason
theorem _root_.solution (hE : ∀ e ∈ equator p, f e = 0) : parallelSup p f 0 = 0 := by
  rw [parallelSup, parallelValues_zero hE, csSup_singleton]
end Gleason

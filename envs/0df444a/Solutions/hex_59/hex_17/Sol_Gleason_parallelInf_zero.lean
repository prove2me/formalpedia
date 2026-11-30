-- Prove2me | solution 1 for Gleason.parallelInf_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:26.204152+00:00
-- url     : https://prove2.me/submissions/74ae6f9b-25b6-4640-9e37-4c4eaefabb2c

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
theorem _root_.solution (hE : ∀ e ∈ equator p, f e = 0) : parallelInf p f 0 = 0 := by
  rw [parallelInf, parallelValues_zero hE, csInf_singleton]
end Gleason

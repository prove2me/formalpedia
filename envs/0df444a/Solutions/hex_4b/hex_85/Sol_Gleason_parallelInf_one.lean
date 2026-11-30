-- Prove2me | solution 1 for Gleason.parallelInf_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:27.063046+00:00
-- url     : https://prove2.me/submissions/30ee5691-8c1e-4768-9887-46071af06142

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_bc.hex_de.Thm_Gleason_parallelValues_one

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) : parallelInf p f 1 = f p := by
  rw [parallelInf, parallelValues_one hp, csInf_singleton]
end Gleason

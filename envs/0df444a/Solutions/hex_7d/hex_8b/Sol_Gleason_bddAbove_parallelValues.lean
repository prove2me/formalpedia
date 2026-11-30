-- Prove2me | solution 1 for Gleason.bddAbove_parallelValues
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:35:02.09748+00:00
-- url     : https://prove2.me/submissions/0a00b3f4-29ad-4cf8-91bb-a10475ff9bb0

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}
namespace Gleason
theorem _root_.solution (h1 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ 1) :
    BddAbove (parallelValues p f l) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨s, ⟨hs, -⟩, rfl⟩
  exact h1 s hs.1
end Gleason

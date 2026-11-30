-- Prove2me | solution 1 for Gleason.bddBelow_parallelValues
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:35:02.835114+00:00
-- url     : https://prove2.me/submissions/f01aebe5-0e7e-433d-86c3-8a7d5a1c0351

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
theorem _root_.solution (h0 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → 0 ≤ f u) :
    BddBelow (parallelValues p f l) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨s, ⟨hs, -⟩, rfl⟩
  exact h0 s hs.1
end Gleason

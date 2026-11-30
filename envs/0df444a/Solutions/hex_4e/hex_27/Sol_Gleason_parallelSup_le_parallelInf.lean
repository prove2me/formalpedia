-- Prove2me | solution 1 for Gleason.parallelSup_le_parallelInf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:49:12.100032+00:00
-- url     : https://prove2.me/submissions/7c55bbae-5359-43db-9b47-3b43633955da

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_c7.hex_2a.Thm_Gleason_parallelValues_nonempty

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1)
    (hmono : ∀ s t : EuclideanSpace ℝ (Fin 3), s ∈ northern p → t ∈ northern p →
      latitude p s < latitude p t → f s ≤ f t)
    {l' : ℝ} (hl : 0 ≤ l) (hl' : l' ≤ 1) (hll' : l < l') :
    parallelSup p f l ≤ parallelInf p f l' := by
  refine csSup_le (parallelValues_nonempty hp ⟨hl, by linarith⟩) ?_
  rintro _ ⟨s, ⟨hs, hsl⟩, rfl⟩
  refine le_csInf (parallelValues_nonempty hp ⟨by linarith, hl'⟩) ?_
  rintro _ ⟨t, ⟨ht, htl⟩, rfl⟩
  exact hmono s t hs ht (by rw [hsl, htl]; exact hll')
end Gleason

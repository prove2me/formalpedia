-- Prove2me | solution 1 for GreedyUniformity.precedes_mem_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:52:05.783233+00:00
-- url     : https://prove2.me/submissions/c5ef7f4d-a158-4f60-a8c8-8cbbec451cf7

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution {l : List V} {u v : V}
    (h : Precedes l u v) : v ∈ l := by
  rcases h with ⟨a, b, c, rfl⟩
  simp
end GreedyUniformity

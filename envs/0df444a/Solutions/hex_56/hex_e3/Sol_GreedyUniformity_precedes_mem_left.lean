-- Prove2me | solution 1 for GreedyUniformity.precedes_mem_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:50:49.352513+00:00
-- url     : https://prove2.me/submissions/022c777c-6d9d-47b2-9e34-6a4b7fe2934d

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
    (h : Precedes l u v) : u ∈ l := by
  rcases h with ⟨a, b, c, rfl⟩
  simp
end GreedyUniformity

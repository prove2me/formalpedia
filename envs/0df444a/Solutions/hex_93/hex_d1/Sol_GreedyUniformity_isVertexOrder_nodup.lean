-- Prove2me | solution 1 for GreedyUniformity.isVertexOrder_nodup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:50:38.085971+00:00
-- url     : https://prove2.me/submissions/4d684bba-9ee1-4f64-9060-9db69637e248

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
theorem _root_.solution {l : List V} (hl : IsVertexOrder l) : l.Nodup := by
  exact (List.Perm.nodup_iff hl).2 (Finset.nodup_toList _)
end GreedyUniformity

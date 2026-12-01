-- Prove2me | solution 1 for GreedyUniformity.greedyScan_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:50:14.497808+00:00
-- url     : https://prove2.me/submissions/edf1747a-ca6f-4379-9de0-fbb63edcf65e

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution (I : Finset V) (a b : List V) :
    greedyScan G I (a ++ b) = greedyScan G (greedyScan G I a) b := by
  induction a generalizing I with
  | nil => rfl
  | cons v a ih =>
      simp only [List.cons_append, greedyScan]
      exact ih (greedyStep G I v)
end GreedyUniformity

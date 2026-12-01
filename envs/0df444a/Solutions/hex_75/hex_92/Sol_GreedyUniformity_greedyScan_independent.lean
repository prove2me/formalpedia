-- Prove2me | solution 1 for GreedyUniformity.greedyScan_independent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:46:40.000163+00:00
-- url     : https://prove2.me/submissions/f01d83ed-fb18-47d6-9a6a-bff562932485

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Theorems.hex_a0.hex_c8.Thm_GreedyUniformity_greedyStep_independent

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution {I : Finset V} (l : List V)
    (hI : IsIndependent G I) : IsIndependent G (greedyScan G I l) := by
  induction l generalizing I with
  | nil => exact hI
  | cons v l ih =>
      exact ih (greedyStep_independent G hI)
end GreedyUniformity

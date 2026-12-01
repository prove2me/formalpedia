-- Prove2me | solution 2 for GreedyUniformity.fibreCount_eq_zero_of_not_maximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:52:01.521195+00:00
-- url     : https://prove2.me/submissions/99fe41f7-e1fd-477f-b9bf-78ac49299a02

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Theorems.hex_34.hex_53.Thm_GreedyUniformity_fibre_eq_empty_of_not_maximal

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) {I : Finset V}
    (hI : ¬ IsMaximalIndependent G I) : fibreCount G I = 0 := by
  simp [fibreCount, fibre_eq_empty_of_not_maximal G hI]
end GreedyUniformity

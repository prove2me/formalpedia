-- Prove2me | solution 1 for GreedyUniformity.fibreCount_pos_of_maximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:56:47.252553+00:00
-- url     : https://prove2.me/submissions/f0eb7893-9a99-439a-9c50-f37cbed96e6c

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_d8.hex_df.Thm_GreedyUniformity_fibre_nonempty_of_maximal

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) {I : Finset V}
    (hI : IsMaximalIndependent G I) :
    0 < fibreCount G I := by
  exact Finset.card_pos.mpr (fibre_nonempty_of_maximal G hI)
end GreedyUniformity

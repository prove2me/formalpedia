-- Prove2me | solution 1 for Scott1980.Neighborhood.Proposition77.proj0Map_rel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:01.173905+00:00
-- url     : https://prove2.me/submissions/97511548-2ca3-41db-aec5-a04082aa8ec9

import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_16.hex_f5.Def_Scott1980_Neighborhood_Combinators77

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (hD : ∀ X, D.mem X → X.Nonempty)
namespace Scott1980.Neighborhood.Proposition77
theorem _root_.solution {W Z : Set (List Bool × α)} :
    (proj0Map hD).rel W Z ↔
      MemS D W ∧ MemS D Z ∧ (Z = Gamma D ∨ ∃ Pp Qq, W = embPair Pp Qq ∧ Pp ⊆ Z) := Iff.rfl
end Scott1980.Neighborhood.Proposition77

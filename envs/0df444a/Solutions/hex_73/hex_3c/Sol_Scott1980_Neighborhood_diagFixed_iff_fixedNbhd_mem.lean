-- Prove2me | solution 1 for Scott1980.Neighborhood.diagFixed_iff_fixedNbhd_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:15:28.143043+00:00
-- url     : https://prove2.me/submissions/f7f37e59-9781-4967-8a97-f5ae7029985a

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution (P : ComputablePresentation V) (a : ApproximableMap V V)
    (n : ℕ) : DiagFixed P a n ↔ (fixedNbhd a).mem (P.X n) :=
  (and_iff_right (P.mem_X n)).symm
end Scott1980.Neighborhood

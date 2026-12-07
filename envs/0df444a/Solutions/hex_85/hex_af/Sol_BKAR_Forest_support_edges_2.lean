-- Prove2me | solution 2 for BKAR.Forest.support_edges
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:16:41.825836+00:00
-- url     : https://prove2.me/submissions/9b8fbebd-93cb-4343-bfab-e30741aa5f37

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Sym.Sym2
import Definitions.hex_35.hex_8b.Def_BKAR_Forest
set_option autoImplicit false
open BKAR
open BKAR.Forest
variable {V} [Fintype V] [DecidableEq V]
theorem solution (F : Forest V) :
    F.support.edges = F.edges := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

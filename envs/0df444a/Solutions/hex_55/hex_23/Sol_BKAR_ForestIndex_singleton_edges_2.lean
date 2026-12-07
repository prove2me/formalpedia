-- Prove2me | solution 2 for BKAR.ForestIndex.singleton_edges
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:24:44.2307+00:00
-- url     : https://prove2.me/submissions/5bb3a162-1846-4233-9a93-5bd14bbd48ca

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Sym.Sym2
import Definitions.hex_35.hex_8b.Def_BKAR_Forest
set_option autoImplicit false
open BKAR
open BKAR.ForestIndex
variable {V} [Fintype V] [DecidableEq V]
theorem solution (e : Edge V) :
    (singleton e : ForestIndex V).edges = {e} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

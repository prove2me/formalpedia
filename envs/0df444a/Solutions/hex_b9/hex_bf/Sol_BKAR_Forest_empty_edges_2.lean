-- Prove2me | solution 2 for BKAR.Forest.empty_edges
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:44.785235+00:00
-- url     : https://prove2.me/submissions/1101fdeb-39c0-4ad1-aaaf-eb3d2e722932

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
theorem solution (V : Type*) [Fintype V] [DecidableEq V] :
    (empty V).edges = ∅ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

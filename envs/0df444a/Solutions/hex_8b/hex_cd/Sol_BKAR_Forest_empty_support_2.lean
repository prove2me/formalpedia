-- Prove2me | solution 2 for BKAR.Forest.empty_support
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:21:58.685319+00:00
-- url     : https://prove2.me/submissions/5e08a272-35a9-4d12-9eb0-e46d609be8b7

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
theorem solution :
    (empty V).support = ⟨∅, ⟨emptyAcyclicEdgeSetData⟩⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

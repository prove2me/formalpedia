-- Prove2me | solution 1 for Finset.Nonempty.sSup_eq_max_u0027__p2m_c7f74e461e03
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:17:17.686145+00:00
-- url     : https://prove2.me/submissions/7c352ba7-d0df-49c8-99aa-2262717a6939

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed



variable {α ι : Type*} [CompleteLinearOrder α]

-- Move those next to the ciInf/ciSup versions

theorem solution {s : Finset α} (h : s.Nonempty) : sSup ↑s = s.max' h :=
  eq_of_forall_ge_iff fun _ => (csSup_le_iff s.bddAbove h.to_set).trans (s.max'_le_iff h).symm

-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.boundedMonotoneClockLateIncrementsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:46:57.34953+00:00
-- url     : https://prove2.me/submissions/e58688c1-de29-418c-8686-07cc6040d5eb

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open Filter Set
open scoped NNReal
set_option autoImplicit false

/-- For a bounded monotone clock, every increment starting sufficiently
late is smaller than any prescribed positive tolerance. -/
theorem solution (l : NNReal → NNReal) (hl : Monotone l)
    (hb : BddAbove (Set.range l)) (delta : NNReal) (hd : 0 < delta) :
    ∃ N : Nat, ∀ s t : NNReal, (N : NNReal) ≤ s →
      l t - l s < delta := by
  let b := sSup (Set.range l)
  have hle (t : NNReal) : l t ≤ b :=
    le_csSup hb (mem_range_self t)
  by_cases hbd : b < delta
  · exact ⟨0, fun s t _ => (tsub_le_self.trans (hle t)).trans_lt hbd⟩
  have hlt : b - delta < b :=
    tsub_lt_self (lt_of_lt_of_le hd (le_of_not_gt hbd)) hd
  obtain ⟨v, ⟨r, rfl⟩, hr⟩ := exists_lt_of_lt_csSup
    (Set.range_nonempty l) hlt
  obtain ⟨N, hN⟩ := exists_nat_ge r
  refine ⟨N, fun s t hs => ?_⟩
  have hls := hl (hN.trans hs)
  have hbd' : delta ≤ b := le_of_not_gt hbd
  have h : b < l s + delta := by
    calc
      b = b - delta + delta := (tsub_add_cancel_of_le hbd').symm
      _ < l r + delta := add_lt_add_left hr _
      _ ≤ l s + delta := add_le_add_left hls _
  by_cases hst : l s ≤ l t
  · have h' : (b : Real) < (l s : Real) + delta := by exact_mod_cast h
    have h'' : (l t : Real) ≤ b := by exact_mod_cast hle t
    exact_mod_cast (show ((l t - l s : NNReal) : Real) < delta by
      rw [NNReal.coe_sub hst]
      linarith)
  · rw [tsub_eq_zero_of_le (le_of_not_ge hst)]
    exact hd

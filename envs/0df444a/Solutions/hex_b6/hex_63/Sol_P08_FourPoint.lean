-- Prove2me | solution 1 for P08_FourPoint
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:44:30.547855+00:00
-- url     : https://prove2.me/submissions/db27ca5e-e8d4-489c-adef-d3e5a9b4825e

import Definitions.hex_ac.hex_fe.Def_P08_FourPointModel

open FourPointRing

theorem solution : FourPointRing.Statement := by
  intro r hr
  have noZero (c : Int) (hc : 0 ≤ c ∧ c < 4*r+1) :
      ¬ (near r r c ∧ near r (3*r) c ∧ near r (4*r) c) := by
    unfold near
    omega
  refine {
    uncovered := fun c hc h => noZero c hc h.2
    deleteR := ?_
    deleteTriple := ?_
    deleteZero := noZero
    deleteFour := ?_
    arcR := ?_
    arcSmall := ?_
    arcLarge := ?_
  }
  · unfold near; omega
  · unfold near; omega
  · intro c hc
    unfold near
    omega
  · unfold legal atLeastOneNear near forward
    split <;> omega
  · intro hsmall
    unfold legal atLeastOneNear near forward
    split <;> omega
  · intro hlarge x hx h
    have hstep := h.1.2
    unfold forward at hstep
    rcases hx with h0 | h1 | h2
    all_goals subst x <;> split at hstep <;> omega

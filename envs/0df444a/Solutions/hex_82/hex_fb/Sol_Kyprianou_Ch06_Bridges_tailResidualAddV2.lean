-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailResidualAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T17:15:43.258613+00:00
-- url     : https://prove2.me/submissions/32e6afff-f30a-4e93-9cb9-eb34e53a4264

import Mathlib
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution
    (life : WithTop NNReal) (s t : NNReal) (h : life ≠ ⊤) :
    ((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) = ((life.untopD 0 - s - t : NNReal) : WithTop NNReal) := by
  have hlife : ∃ r : NNReal, (r : WithTop NNReal) = life := by
    exact WithTop.ne_top_iff_exists.mp h
  obtain ⟨r, hr⟩ := hlife
  subst hr
  have hcoe : WithTop.untopD 0 (↑r : WithTop NNReal) = r := by
    exact WithTop.untopD_coe 0 r
  rw [hcoe]
  have hsplit : r - (s + t) = r - s - t := by
    exact tsub_add_eq_tsub_tsub r s t
  have hcoe2 : WithTop.untopD 0 (↑r : WithTop NNReal) = r := by
    exact WithTop.untopD_coe 0 r
  have hstep1 : (r - (s + t) : NNReal) = r - s - t := by
    exact hsplit
  have hstep2 : ((r - (s + t) : NNReal) : WithTop NNReal) = ((r - s - t : NNReal) : WithTop NNReal) := by
    rw [hsplit]
  have hadd_comm : s + t = t + s := by
    exact add_comm s t
  have hcombine : r - (s + t) = r - s - t := by
    exact tsub_add_eq_tsub_tsub r s t
  have htrans : r - (s + t) = r - (s + t) := by
    rfl
  have htrans2 : r - s - t = r - s - t := by
    rfl
  have hle1 : r - (s + t) ≤ r := by
    exact tsub_le_self
  have hle2 : r - s - t ≤ r := by
    exact le_trans tsub_le_self tsub_le_self
  have hzero : (0 : NNReal) ≤ r := by
    exact bot_le
  have hrefl : s + t = s + t := by
    rfl
  rw [hsplit]

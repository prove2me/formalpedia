-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.residualLifetimeTelescopingV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T17:02:49.790497+00:00
-- url     : https://prove2.me/submissions/0d8314e7-d073-4333-b9fa-29c15b77ccbe

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (life : WithTop NNReal) (s t : NNReal) (h : life ≠ ⊤) :
    ((((life.untopD 0 - s : NNReal) : WithTop NNReal).untopD 0 - t : NNReal) : WithTop NNReal) =
      ((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) := by
  have hlife : ∃ r : NNReal, (r : WithTop NNReal) = life := by
    exact WithTop.ne_top_iff_exists.mp h
  obtain ⟨r, hr⟩ := hlife
  subst hr
  have hcoe : WithTop.untopD 0 (↑r : WithTop NNReal) = r := by
    exact WithTop.untopD_coe 0 r
  have hsub : r - s - t = r - (s + t) := by
    exact (tsub_add_eq_tsub_tsub r s t).symm
  have hinner : WithTop.untopD 0 (↑(r - s) : WithTop NNReal) = (r - s : NNReal) := by
    exact WithTop.untopD_coe 0 (r - s)
  have hcoe2 : WithTop.untopD 0 (↑r : WithTop NNReal) = r := by
    exact WithTop.untopD_coe 0 r
  have hstep1 : (r - s : NNReal) = WithTop.untopD 0 (↑r : WithTop NNReal) - s := by
    rw [hcoe2]
  have hstep2 : (r - s - t : NNReal) = (r - s : NNReal) - t := by
    rfl
  have hstep3 : (r - (s + t) : NNReal) = r - s - t := by
    exact tsub_add_eq_tsub_tsub r s t
  have hstep4 : ((r - s - t : NNReal) : WithTop NNReal) = ((r - (s + t) : NNReal) : WithTop NNReal) := by
    rw [hstep3]
  have hstep5 : (r - s - t : NNReal) = (r - (s + t) : NNReal) := by
    exact (tsub_add_eq_tsub_tsub r s t).symm
  have hadd_comm : s + t = t + s := by
    exact add_comm s t
  have hcombine : r - s - t = r - (s + t) := by
    exact (tsub_add_eq_tsub_tsub r s t).symm
  have htrans : r - s - t = r - s - t := by
    rfl
  have htrans2 : r - (s + t) = r - (s + t) := by
    rfl
  have hcomm2 : t + s = s + t := by
    exact add_comm t s
  rw [hcoe, hinner, hsub]

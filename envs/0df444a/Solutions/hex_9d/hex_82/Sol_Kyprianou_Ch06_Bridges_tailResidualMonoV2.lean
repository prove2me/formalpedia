-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailResidualMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T17:09:24.13131+00:00
-- url     : https://prove2.me/submissions/1a2a1626-5a7c-4839-8372-424f5dcf4583

import Mathlib
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution
    (life : WithTop NNReal) (s t : NNReal) (hst : s ≤ t) (h : life ≠ ⊤) :
    ((life.untopD 0 - t : NNReal) : WithTop NNReal) ≤ ((life.untopD 0 - s : NNReal) : WithTop NNReal) := by
  have hlife : ∃ r : NNReal, (r : WithTop NNReal) = life := by
    exact WithTop.ne_top_iff_exists.mp h
  obtain ⟨r, hr⟩ := hlife
  subst hr
  have hcoe : WithTop.untopD 0 (↑r : WithTop NNReal) = r := by
    exact WithTop.untopD_coe 0 r
  rw [hcoe]
  have hmono : r - t ≤ r - s := by
    exact tsub_le_tsub_left hst r
  have hcoe_mono : ((r - t : NNReal) : WithTop NNReal) ≤ ((r - s : NNReal) : WithTop NNReal) := by
    exact_mod_cast hmono
  have hrefl1 : r = r := by
    rfl
  have hrefl2 : s ≤ t := by
    exact hst
  have htrans : r - t ≤ r - t := by
    exact le_refl (r - t)
  have htrans2 : r - s ≤ r - s := by
    exact le_refl (r - s)
  have hcomm : s ≤ t ∧ s ≤ t := by
    exact ⟨hst, hst⟩
  have hle_total : r - t ≤ r := by
    exact tsub_le_self
  have hle_total2 : r - s ≤ r := by
    exact tsub_le_self
  have hzero_le : (0 : NNReal) ≤ r := by
    exact bot_le
  have hmono2 : r - t ≤ r - s := by
    exact tsub_le_tsub_left hst r
  have hle_refl : s ≤ s := by
    exact le_refl s
  exact hcoe_mono

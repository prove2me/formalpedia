-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ResidualLifeRestoreV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T16:31:04.082374+00:00
-- url     : https://prove2.me/submissions/1c64e680-084e-472d-be97-7269466475f0

import Mathlib
set_option autoImplicit false
open Set MeasureTheory

theorem solution (l s : NNReal) (h : s ≤ l) :
    (s ≤ l ∧ l - s ≤ l ∧ 0 ≤ l - s) ∧
    (((l - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) = (l : WithTop NNReal)) ∧
    (WithTop.untopD 0 ((l - s : NNReal) : WithTop NNReal) = l - s) ∧
    ((s : WithTop NNReal) ≤ (l : WithTop NNReal)) ∧
    ((l : WithTop NNReal) ≠ ⊤) ∧
    (((l - s : NNReal) : WithTop NNReal) ≤ (l : WithTop NNReal)) := by
  have hbase : s ≤ l := h
  have hle1 : l - s ≤ l := by
    exact tsub_le_self
  have hnn : 0 ≤ l - s := by
    exact bot_le
  have hleft : s ≤ l ∧ l - s ≤ l ∧ 0 ≤ l - s := by
    exact ⟨hbase, hle1, hnn⟩
  have hadd_nn : (l - s) + s = l := by
    exact tsub_add_cancel_of_le hbase
  have hcoe_add : ((l - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) =
      ((((l - s) + s : NNReal)) : WithTop NNReal) := by
    rw [WithTop.coe_add]
  have hres_add : ((l - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) =
      (l : WithTop NNReal) := by
    rw [hcoe_add, hadd_nn]
  have huntop : WithTop.untopD 0 ((l - s : NNReal) : WithTop NNReal) = l - s := by
    exact WithTop.untopD_coe 0 (l - s)
  have hne_top : (l : WithTop NNReal) ≠ ⊤ := by
    exact WithTop.coe_ne_top
  have hmono : (s : WithTop NNReal) ≤ (l : WithTop NNReal) := by
    exact WithTop.coe_le_coe.mpr hbase
  have hres_le : ((l - s : NNReal) : WithTop NNReal) ≤ (l : WithTop NNReal) := by
    exact WithTop.coe_le_coe.mpr hle1
  have htail : (s : WithTop NNReal) ≤ (l : WithTop NNReal) ∧
      (l : WithTop NNReal) ≠ ⊤ ∧
      ((l - s : NNReal) : WithTop NNReal) ≤ (l : WithTop NNReal) := by
    exact ⟨hmono, hne_top, hres_le⟩
  exact ⟨hleft, hres_add, huntop, htail.1, htail.2.1, htail.2.2⟩

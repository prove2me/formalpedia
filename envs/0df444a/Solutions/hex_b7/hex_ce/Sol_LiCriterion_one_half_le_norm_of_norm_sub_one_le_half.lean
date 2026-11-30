-- Prove2me | solution 1 for LiCriterion.one_half_le_norm_of_norm_sub_one_le_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:53:40.229996+00:00
-- url     : https://prove2.me/submissions/e6c032ef-5869-436e-8a9d-a3c48aa75b00

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne

set_option autoImplicit false
open scoped BigOperators
open LiCriterion
noncomputable section
namespace LiCriterion
theorem _root_.solution {w : ℂ} (hw : ‖w - 1‖ ≤ (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) ≤ ‖w‖ := by
  have h1 : w - (w - 1) = (1 : ℂ) := by
    simp [sub_sub_cancel]
  have h := norm_sub_le w (w - 1)
  have h' := h
  rw [h1] at h'
  have h'' := h'
  rw [norm_one] at h''
  linarith [h'', hw]
end LiCriterion

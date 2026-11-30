-- Prove2me | solution 1 for LiCriterion.norm_sq_diff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:25:36.793801+00:00
-- url     : https://prove2.me/submissions/cca7069f-df26-4393-a50d-34ffb5134551

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap

set_option autoImplicit false
open LiCriterion
open Complex Real
namespace LiCriterion
theorem _root_.solution (z w : ℂ) : ‖z - w‖ ^ 2 = (z - w).re ^ 2 + (z - w).im ^ 2 := by
  have h1 : ‖z - w‖ ^ 2 = Complex.normSq (z - w) := by
    exact (Complex.normSq_eq_norm_sq (z - w)).symm
  rw [h1, Complex.normSq_apply, sub_re, sub_im, sq, sq]
end LiCriterion

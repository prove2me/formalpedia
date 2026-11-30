-- Prove2me | solution 1 for fix_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:16:45.290878+00:00
-- url     : https://prove2.me/submissions/87d9f760-d9a7-47ef-a490-26a3e1bbcfe8

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
import Theorems.hex_58.hex_e7.Thm_append_measurable
import Theorems.hex_fb.hex_b4.Thm_P2M_append_measurable__47feaba506f9
attribute [local fun_prop] append_measurable
attribute [local fun_prop] append_measurable'

set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
theorem _root_.solution {d : ℕ} {F : (Fin (d + 1) → ℝ) → ENNReal} (hF : Measurable F) (x : Fin d → ℝ)
    : Measurable (fix F x) := by
  unfold fix
  fun_prop

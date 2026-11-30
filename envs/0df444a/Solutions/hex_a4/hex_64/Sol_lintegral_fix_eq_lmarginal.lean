-- Prove2me | solution 1 for lintegral_fix_eq_lmarginal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:17:31.675327+00:00
-- url     : https://prove2.me/submissions/8c1408fe-2b1a-4e9a-bdd1-e8f59ba2d5ac

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
import Theorems.hex_2b.hex_81.Thm_lintegral_fin1
import Theorems.hex_58.hex_e7.Thm_append_measurable
import Theorems.hex_fb.hex_b4.Thm_P2M_append_measurable__47feaba506f9
import Theorems.hex_97.hex_fc.Thm_fix_measurable
attribute [local fun_prop] append_measurable
attribute [local fun_prop] append_measurable'
attribute [local fun_prop] fix_measurable

set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
theorem _root_.solution {d : ℕ}
    (F : (Fin (d + 2) → ℝ) → ENNReal) (x1 : Fin (d + 1) → ℝ)
    : ∫⁻ y : Fin 1 → ℝ, (fix F x1) y = (∫⋯∫⁻_{⟨d+1, by simp⟩}, F) (append x1 default) := by
  have h_lmarginal_singleton := lmarginal_singleton F ⟨d+1, by simp⟩ (μ := fun _ ↦ volume)
  suffices ∫⁻ (y : ℝ), F (Function.update (append x1 default) ⟨d + 1, by simp⟩ y)
      = ∫⁻ (y : Fin 1 → ℝ), fix F x1 y by
    rw [congrFun h_lmarginal_singleton (append x1 default), this]
  rw [lintegral_fin1]
  unfold fix append Function.update
  simp_all only [Pi.default_def, eq_rec_constant, Fin.default_eq_zero, Fin.isValue, dite_eq_ite,
    Function.comp_apply]
  congr; ext; congr; ext i; split
  case e_f.isTrue => simp_all
  case e_f.isFalse h => simp [Fin.val_lt_last h]

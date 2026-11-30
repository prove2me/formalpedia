-- Prove2me | solution 1 for Formalism.MainNotions.J.family_scale_epsilon_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:59:15.143133+00:00
-- url     : https://prove2.me/submissions/b8b4a10f-5ad2-4f62-b6cf-5e660532db2e

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ed.hex_3f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVi
import Theorems.hex_ac.hex_92.Thm_Formalism_MainNotions_FamCore_L_ez


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : Formalism.MainNotions.ArithmeticCylinders.FamilyExpDeficitBound' Fm) : Formalism.MainNotions.LocalQuadraticParts.IrreducibilityFamily Fm := by
  obtain ⟨x0, h⟩ := h
  refine ⟨max x0 (Fm.x1 + 1), fun x hx i => ?_⟩
  have hx1 : Fm.x1 < x := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hx)
  have := h x (le_trans (le_max_left _ _) hx) i
  unfold Formalism.MainNotions.LocalQuadraticParts.adm22
  rw [Fm.L_x x i hx1, Fm.L_ez x i]
  exact this
end Formalism.MainNotions.J

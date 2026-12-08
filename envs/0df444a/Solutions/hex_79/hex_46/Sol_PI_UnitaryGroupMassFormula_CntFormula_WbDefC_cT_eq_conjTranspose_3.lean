-- Prove2me | solution 3 for PI.UnitaryGroupMassFormula.CntFormula.WbDefC.cT_eq_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:09:42.28823+00:00
-- url     : https://prove2.me/submissions/288ab388-038d-4e54-8d4c-3a3c6db95c00

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_77.hex_38.Def_Lemmata_MiscLemmasI_Imports
import Definitions.hex_ea.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CTEqConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.WbDefC
theorem solution {m k : Type} (P : Matrix m k ℂ) :
    Formalism.UG.cT (starRingEnd ℂ) P = Pᴴ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Formalism.UG.cT; try unfold starRingEnd; first | rfl | ring | abel | norm_num | simp_all | grind)

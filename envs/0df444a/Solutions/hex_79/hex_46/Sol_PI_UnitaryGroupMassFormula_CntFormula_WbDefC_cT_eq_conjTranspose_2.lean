-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.CntFormula.WbDefC.cT_eq_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:36:57.958636+00:00
-- url     : https://prove2.me/submissions/82509943-f22e-479f-a489-0a0c301ee813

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

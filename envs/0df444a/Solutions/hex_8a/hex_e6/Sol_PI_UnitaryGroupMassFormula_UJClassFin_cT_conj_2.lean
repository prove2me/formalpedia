-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.UJClassFin.cT_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:01.545982+00:00
-- url     : https://prove2.me/submissions/fdfdfd92-5f04-4afb-924f-4e285693788b

import Definitions.hex_20.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_ClassFiniteOf
import Definitions.hex_8a.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_PosDefOfDefiniteSignatureHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassFin
open PI.UJClassFin
theorem solution {m : Type} (X : Matrix m m ℂ) : cT (starRingEnd ℂ) X = Xᴴ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

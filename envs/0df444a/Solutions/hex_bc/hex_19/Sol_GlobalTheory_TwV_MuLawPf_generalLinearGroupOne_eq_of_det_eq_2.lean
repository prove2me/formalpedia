-- Prove2me | solution 2 for GlobalTheory.TwV.MuLawPf.generalLinearGroupOne_eq_of_det_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:31:20.235962+00:00
-- url     : https://prove2.me/submissions/66f11616-779f-4ba6-8ebf-0e8ec6aa7db3

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_14.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelChainCharactersAlgebraicUnitaryPointsStatement
import Definitions.hex_1c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelStepCharacterEqOneIntegralUnitaryStatement
import Definitions.hex_56.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelChainCharacterNormOneEqInfinityTypeStatement
import Definitions.hex_91.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterLawsNormOneIdelesOfKernelChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG Formalism.L2.Forms
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.MuLawPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution {R : Type} [CommRing R] {g h : GL (Fin 1) R}
    (e : Matrix.GeneralLinearGroup.det g = Matrix.GeneralLinearGroup.det h) : g = h := by
  ext i j
  fin_cases i
  fin_cases j
  have h1 := congrArg Units.val e
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one] at h1
  simpa using h1

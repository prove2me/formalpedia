-- Prove2me | solution 2 for GlobalTheory.CellLowerScalar.det_scalar_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:10:20.795486+00:00
-- url     : https://prove2.me/submissions/154d9cc4-3f4d-4200-8fda-df01aadb5bf6

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.CellLowerScalar
open GlobalTheory.SplitWeil
theorem solution {k : Type} [Field k] (n : ℕ) (t : kˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) t) = t ^ n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

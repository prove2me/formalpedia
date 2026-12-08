-- Prove2me | solution 3 for GlobalTheory.CellLowerScalar.det_scalar_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:15:41.482485+00:00
-- url     : https://prove2.me/submissions/096c0f5c-2c49-4c79-bb64-d4c9a85a3fbd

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold GeneralLinearGroup.det; try unfold GeneralLinearGroup.scalar; first | rfl | omega | ring | norm_num | simp_all | grind)

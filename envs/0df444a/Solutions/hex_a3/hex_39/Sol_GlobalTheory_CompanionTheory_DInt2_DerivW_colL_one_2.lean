-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.DInt2.DerivW.colL_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T01:46:29.068826+00:00
-- url     : https://prove2.me/submissions/a1c0ea5b-bbf3-491f-b231-20b2c5c03bfa

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_6f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.DerivW
theorem solution (X : M22) : colL 1 X = be X := by 
  simp [colL, be, cf]
  ring

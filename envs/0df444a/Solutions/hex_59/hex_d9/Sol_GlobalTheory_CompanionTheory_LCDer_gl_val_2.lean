-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LCDer.gl_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:53:03.934045+00:00
-- url     : https://prove2.me/submissions/1342da7e-41b6-4dd7-834f-800c506664a8

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer
theorem solution (M : complexMatrix3) (hM : (Matrix.of M).det ≠ 0) :
    ((gl M hM : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.of M := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all

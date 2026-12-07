-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LCDer.ellc_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:41:30.009994+00:00
-- url     : https://prove2.me/submissions/4bd9f8bc-680e-4d9c-baf2-23602134ea69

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
theorem solution (M : complexMatrix3) (i j : Fin 3) (m : complexMatrix3) :
    ellc M i j m = (starRingEnd ℂ) (((Matrix.of M)⁻¹ * Matrix.of m) i j) := by 
  rfl

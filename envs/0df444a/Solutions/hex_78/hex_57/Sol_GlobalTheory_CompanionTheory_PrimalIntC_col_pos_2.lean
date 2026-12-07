-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PrimalIntC.col_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:26:54.877914+00:00
-- url     : https://prove2.me/submissions/61f98663-ff07-4b73-ad7a-0787654a1069

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC
theorem solution (h : M22) (hd : (Matrix.of h).det ≠ 0) : 0 < ‖h 0 0‖ ^ 2 + ‖h 1 0‖ ^ 2 := by
  by_contra hle
  have hle' : ‖h 0 0‖ ^ 2 + ‖h 1 0‖ ^ 2 ≤ 0 := not_lt.mp hle
  have h0 : ‖h 0 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖h 0 0‖, sq_nonneg ‖h 1 0‖]
  have h1 : ‖h 1 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖h 0 0‖, sq_nonneg ‖h 1 0‖]
  have hz0 : h 0 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hz1 : h 1 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
  apply hd
  rw [Matrix.det_fin_two]
  simp [hz0, hz1]

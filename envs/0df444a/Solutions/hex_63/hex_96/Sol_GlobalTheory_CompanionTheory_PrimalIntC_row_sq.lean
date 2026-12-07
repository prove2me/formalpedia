-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PrimalIntC.row_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:26:56.710497+00:00
-- url     : https://prove2.me/submissions/1ae4ec74-6abe-488b-8dc0-30b8ceff2aee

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
theorem solution (h : M22) (hd : (Matrix.of h).det ≠ 0) :
    ‖((Matrix.of h)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
      ‖((Matrix.of h)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 =
      (‖h 0 0‖ ^ 2 + ‖h 1 0‖ ^ 2) / ‖(Matrix.of h).det‖ ^ 2 := by
  have hrow : ((Matrix.of h)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -h 1 0 / (Matrix.of h).det ∧
      ((Matrix.of h)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = h 0 0 / (Matrix.of h).det := by
    rw [Matrix.inv_def]
    simp [Matrix.adjugate_fin_two, Ring.inverse_eq_inv', div_eq_inv_mul]
  rw [hrow.1, hrow.2, norm_div, norm_neg, norm_div, div_pow, div_pow, ← add_div, add_comm]

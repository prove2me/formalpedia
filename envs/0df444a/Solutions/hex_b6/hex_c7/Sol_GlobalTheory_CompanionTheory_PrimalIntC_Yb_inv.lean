-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PrimalIntC.Yb_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:32:47.586814+00:00
-- url     : https://prove2.me/submissions/2c011174-f54f-4fef-9387-dbf3efaae51a

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
import Theorems.hex_78.hex_57.Thm_GlobalTheory_CompanionTheory_PrimalIntC_col_pos
import Theorems.hex_63.hex_96.Thm_GlobalTheory_CompanionTheory_PrimalIntC_row_sq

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
namespace GlobalTheory.CompanionTheory.PrimalIntC
theorem _root_.solution (h : M22) (hd : (Matrix.of h).det ≠ 0) :
    Yb ((Matrix.of h)⁻¹) = ‖(Matrix.of h).det‖ ^ 2 / (‖h 0 0‖ ^ 2 + ‖h 1 0‖ ^ 2) ^ 2 := by
  have hA : ‖(Matrix.of h).det‖ ≠ 0 := norm_ne_zero_iff.2 hd
  have hc := (col_pos h hd).ne'
  unfold Yb
  rw [row_sq h hd, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv]
  field_simp
end GlobalTheory.CompanionTheory.PrimalIntC

-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PrimalIntC.row_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:52.114537+00:00
-- url     : https://prove2.me/submissions/18bde19c-1640-4c72-8f63-904c7b119ef7

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
import Theorems.hex_c3.hex_8c.Thm_GlobalTheory_CompanionTheory_PrimalIntC_inv_row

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
    ‖((Matrix.of h)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
      ‖((Matrix.of h)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 =
      (‖h 0 0‖ ^ 2 + ‖h 1 0‖ ^ 2) / ‖(Matrix.of h).det‖ ^ 2 := by
  obtain ⟨e0, e1⟩ := inv_row h hd
  have hA : ‖(Matrix.of h).det‖ ≠ 0 := norm_ne_zero_iff.2 hd
  rw [e0, e1, norm_div, norm_div, norm_neg]
  field_simp
  ring
end GlobalTheory.CompanionTheory.PrimalIntC

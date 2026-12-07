-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementKFinC.norm_det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:21.048011+00:00
-- url     : https://prove2.me/submissions/b5c91a96-cf9c-43e8-aa9d-061451a1ee35

import Mathlib
import Definitions.hex_a0.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_TemperedDerivatives_StepsD
import Definitions.hex_05.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzStable
import Definitions.hex_d8.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeKFixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3.K Ad3.K.LC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementKFinC
open GlobalTheory.CompanionTheory.GodementSectionC
namespace GlobalTheory.CompanionTheory.GodementKFinC
theorem _root_.solution (o : Matrix (Fin 3) (Fin 3) ℂ) (ho : o * oᴴ = 1) : ‖o.det‖ = 1 := by
  have h : o.det * (starRingEnd ℂ) o.det = 1 := by
    have := congrArg Matrix.det ho
    rwa [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this
  rw [Complex.mul_conj'] at h
  have h' : ‖o.det‖ ^ 2 = 1 := by exact_mod_cast h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'
end GlobalTheory.CompanionTheory.GodementKFinC

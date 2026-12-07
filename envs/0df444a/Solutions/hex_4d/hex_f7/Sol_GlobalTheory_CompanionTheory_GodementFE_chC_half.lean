-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.chC_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:34:02.891883+00:00
-- url     : https://prove2.me/submissions/006c0a55-d6e9-4fee-a02c-0a1ff2a2a25f

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_6a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementFunctionalEquation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.GodementFE
theorem _root_.solution (p : ℤ) (a : ℂˣ) : chC p (1 / 2) a = ph p a * ((‖(a : ℂ)‖ : ℝ) : ℂ) := by
  unfold chC ph
  congr 1
  have h0 : (0 : ℝ) ≤ ‖(a : ℂ)‖ := norm_nonneg _
  have e : (((‖(a : ℂ)‖ ^ 2 : ℝ)) : ℂ) ^ (1 / 2 : ℂ) = (((‖(a : ℂ)‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    norm_num
  rw [e, ← Real.sqrt_eq_rpow, Real.sqrt_sq h0]
end GlobalTheory.CompanionTheory.GodementFE

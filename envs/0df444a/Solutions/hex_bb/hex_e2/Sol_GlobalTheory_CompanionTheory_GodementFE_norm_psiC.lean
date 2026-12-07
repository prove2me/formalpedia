-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.norm_psiC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:12.656587+00:00
-- url     : https://prove2.me/submissions/c8197889-e12a-4802-9c3c-b79c7b15c253

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff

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
theorem _root_.solution (x : ℂ) : ‖psiC x‖ = 1 := by
  have : -2 * (Real.pi : ℂ) * Complex.I * (2 * (x.re : ℂ)) = ((-(4 * Real.pi * x.re) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [psiC, this, Complex.norm_exp_ofReal_mul_I]
end GlobalTheory.CompanionTheory.GodementFE

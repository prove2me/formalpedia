-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.chC_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:58:21.669354+00:00
-- url     : https://prove2.me/submissions/263835be-9802-46da-8135-cd589b0c9c69

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_6a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementFunctionalEquation
import Theorems.hex_0d.hex_79.Thm_GlobalTheory_CompanionTheory_GodementFE_e_ne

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
theorem _root_.solution (p : ℤ) (s : ℂ) (a b : ℂˣ) : chC p s (a * b) = chC p s a * chC p s b := by
  unfold chC
  have h1 : ((a * b : ℂˣ) : ℂ) = (a : ℂ) * b := rfl
  have h2 : ((a : ℂ) * b) / (‖(a : ℂ) * b‖ : ℂ) = ((a : ℂ) / ‖(a : ℂ)‖) * ((b : ℂ) / ‖(b : ℂ)‖) := by
    have := e_ne a
    have := e_ne b
    rw [norm_mul]
    push_cast
    rw [mul_div_mul_comm]
  have h3 : (((‖(a : ℂ) * b‖ ^ 2 : ℝ)) : ℂ) ^ s =
      (((‖(a : ℂ)‖ ^ 2 : ℝ)) : ℂ) ^ s * (((‖(b : ℂ)‖ ^ 2 : ℝ)) : ℂ) ^ s := by
    rw [norm_mul, mul_pow, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  rw [h1, h2, h3, mul_zpow]
  ring
end GlobalTheory.CompanionTheory.GodementFE

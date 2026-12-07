-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.norm_chC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:33:38.562703+00:00
-- url     : https://prove2.me/submissions/4359edb6-ecbf-4446-9bc6-a24d902529ab

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_6a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementFunctionalEquation
import Theorems.hex_65.hex_31.Thm_GroundTheory_LocalField_Abstract_norm_norm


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
theorem _root_.solution (p : ℤ) (s : ℂ) (a : ℂˣ) : ‖chC p s a‖ = ‖(a : ℂ)‖ ^ (2 * s.re) := by
  have hp : 0 < ‖(a : ℂ)‖ := norm_pos_iff.2 a.ne_zero
  have h1 : ‖((a : ℂ) / (‖(a : ℂ)‖ : ℂ))‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hp.ne']
  unfold chC
  rw [norm_mul, norm_zpow, h1, _root_.one_zpow, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  norm_num
end GlobalTheory.CompanionTheory.GodementFE

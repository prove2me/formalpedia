-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilCentral.cpow_half_sq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:29:54.342964+00:00
-- url     : https://prove2.me/submissions/09af84cc-39f0-4b74-b27a-06f9b8dff6f3

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_01.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWConstMul
import Definitions.hex_04.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralCompUnitMul
import Definitions.hex_2f.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCentralCharacterHypothesis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilCentral
namespace GlobalTheory.CompanionTheory.WeilCentral
theorem _root_.solution (m d : ℝ) (hm : 0 < m) (hd : 0 ≤ d) :
    (((m ^ 2 * d : ℝ)) : ℂ) ^ (1 / 2 : ℂ) = (m : ℂ) * ((d : ℂ) ^ (1 / 2 : ℂ)) := by
  have h0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 : (((m * m : ℝ)) : ℂ) ^ (1 / 2 : ℂ) = (m : ℂ) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hm.le hm.le, ← Complex.cpow_add _ _ h0]
    norm_num
  rw [show m ^ 2 * d = (m * m) * d by ring, Complex.ofReal_mul (m * m) d,
    Complex.mul_cpow_ofReal_nonneg (mul_nonneg hm.le hm.le) hd, h1]
end GlobalTheory.CompanionTheory.WeilCentral

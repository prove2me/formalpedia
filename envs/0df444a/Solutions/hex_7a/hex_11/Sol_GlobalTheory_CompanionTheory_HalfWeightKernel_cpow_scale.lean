-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeightKernel.cpow_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:42.36215+00:00
-- url     : https://prove2.me/submissions/3a676815-adf5-41f9-ac97-6f99f605b486

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_67.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOneAddSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex MeasureTheory Filter Asymptotics
open scoped FourierTransform Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightKernel
namespace GlobalTheory.CompanionTheory.HalfWeightKernel
theorem _root_.solution {y : ℝ} (hy : 0 < y) {w : ℂ} (hw : w ≠ 0) (r : ℂ) :
    ((y : ℂ) * w) ^ r = (y : ℂ) ^ r * w ^ r := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hy0 hw), cpow_def_of_ne_zero hy0, cpow_def_of_ne_zero hw,
    ← Complex.exp_add, Complex.log_ofReal_mul hy hw, ofReal_log hy.le]
  congr 1
  ring
end GlobalTheory.CompanionTheory.HalfWeightKernel

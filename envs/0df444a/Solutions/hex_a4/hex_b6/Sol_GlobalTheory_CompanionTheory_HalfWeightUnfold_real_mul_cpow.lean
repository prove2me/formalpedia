-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeightUnfold.real_mul_cpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:27.359387+00:00
-- url     : https://prove2.me/submissions/989b4784-a98d-437e-bcf8-9b4a2271ba9b

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_04.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NeZeroOfRePos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open Complex CongruenceSubgroup
open scoped MatrixGroups ModularForm ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightUnfold
namespace GlobalTheory.CompanionTheory.HalfWeightUnfold
theorem _root_.solution {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ≠ 0) (c : ℂ) :
    ((r : ℂ) * x) ^ c = (r : ℂ) ^ c * x ^ c := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hr0 hx), cpow_def_of_ne_zero hr0, cpow_def_of_ne_zero hx,
    Complex.log_ofReal_mul hr hx, ← exp_add, Complex.ofReal_log hr.le]
  congr 1
  ring
end GlobalTheory.CompanionTheory.HalfWeightUnfold

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntegralWeight.norm_exp_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:08.446562+00:00
-- url     : https://prove2.me/submissions/ccc5ad3b-27b8-45aa-8a00-9f71030c4512

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_07.hex_f0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailBis
import Definitions.hex_1a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingOfBound
import Theorems.hex_e7.hex_a3.Thm_GlobalTheory_CompanionTheory_HalfIntegralWeight_exp_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open MeasureTheory Complex Filter Topology
open scoped ComplexConjugate Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegralWeight
namespace GlobalTheory.CompanionTheory.HalfIntegralWeight
theorem _root_.solution (c x y : ℝ) :
    ‖cexp (2 * π * I * c * ((x : ℂ) + y * I))‖ = Real.exp (-(2 * π * c * y)) := by
  rw [exp_split, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
end GlobalTheory.CompanionTheory.HalfIntegralWeight

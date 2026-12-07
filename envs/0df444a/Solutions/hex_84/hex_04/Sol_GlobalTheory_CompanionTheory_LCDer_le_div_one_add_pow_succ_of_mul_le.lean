-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.le_div_one_add_pow_succ_of_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:21.58281+00:00
-- url     : https://prove2.me/submissions/30beb3ef-c4c6-4c33-9550-351bf89e619f

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivative

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology LineDeriv
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer
namespace GlobalTheory.CompanionTheory.LCDer
theorem _root_.solution {a u v c S : ℝ} (ha : 0 ≤ a) (hu : 0 < u) (hc : 0 ≤ c) (huv : u ≤ c * v)
    (h : v ^ 7 * a ≤ S) : a ≤ c ^ 7 * S * u ^ (-(7 : ℝ)) := by
  rw [Real.rpow_neg hu.le, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [le_mul_inv_iff₀ (by positivity)]
  calc a * u ^ 7 ≤ a * (c * v) ^ 7 := by gcongr
    _ = c ^ 7 * (v ^ 7 * a) := by ring
    _ ≤ c ^ 7 * S := by gcongr
end GlobalTheory.CompanionTheory.LCDer

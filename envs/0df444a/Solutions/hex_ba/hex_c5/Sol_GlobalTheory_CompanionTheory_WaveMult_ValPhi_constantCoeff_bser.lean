-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.ValPhi.constantCoeff_bser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:32:21.448573+00:00
-- url     : https://prove2.me/submissions/7ccb1e4f-df8e-4d7c-99f5-3fe396d38e25

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_ea.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandSeriesShiftIdentityStatement
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValueNegation
import Theorems.hex_46.hex_38.Thm_GlobalTheory_CompanionTheory_WaveMult_ValPhi_coeff_bser

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.ValPhi
open PowerSeries
variable (N : ℂ) (τ : ℕ → ℂ)
namespace GlobalTheory.CompanionTheory.WaveMult.ValPhi
theorem _root_.solution (j : ℕ) : constantCoeff (bser N τ j) = bco N τ 0 j := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_bser]
end GlobalTheory.CompanionTheory.WaveMult.ValPhi

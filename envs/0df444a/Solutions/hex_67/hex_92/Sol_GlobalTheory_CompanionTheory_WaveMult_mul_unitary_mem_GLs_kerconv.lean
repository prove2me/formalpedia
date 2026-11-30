-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.mul_unitary_mem_GLs_kerconv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:09:35.826142+00:00
-- url     : https://prove2.me/submissions/1beeb81c-7ebe-490c-a322-fec292ad3efb

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_8b.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelCompositionStatement
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqSumOfKernel
import Definitions.hex_cc.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralConvApplyEq
import Definitions.hex_f6.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KRegConv
import Definitions.hex_4b.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvRightEquivariant
import Definitions.hex_e3.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelConvolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult
namespace GlobalTheory.CompanionTheory.WaveMult
theorem _root_.solution {n : ℕ} {y : Mat n} (hy : y ∈ GLs n)
    (k₂ : Matrix.unitaryGroup (Fin n) ℂ) : y * k₂.1 ∈ GLs n := by
  have h1 : y.det ≠ 0 := hy
  have h2 : (k₂.1 : Mat n).det ≠ 0 := by
    have h3 : (star k₂.1 * k₂.1 : Mat n) = 1 := Unitary.star_mul_self_of_mem k₂.2
    intro h0
    have h4 := congrArg Matrix.det h3
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h4
    exact zero_ne_one h4
  change (y * k₂.1).det ≠ 0
  rw [Matrix.det_mul]
  exact mul_ne_zero h1 h2
end GlobalTheory.CompanionTheory.WaveMult

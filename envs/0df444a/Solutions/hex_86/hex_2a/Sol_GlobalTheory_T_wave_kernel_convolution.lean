-- Prove2me | solution 1 for GlobalTheory.T.wave_kernel_convolution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:45:52.543658+00:00
-- url     : https://prove2.me/submissions/0044b87a-f9d8-495f-9d7f-54f29b89df09

import Mathlib
import Definitions.hex_e3.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelConvolution
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelConvolutionStatement
import Theorems.hex_ee.hex_2e.Thm_GlobalTheory_CompanionTheory_WaveMult_conv_eq_of_isKer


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LgFacts → Unimod → RCalc → WaveSpeed → WaveEx → KerUniq → ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (E : KMod n) (w w' : List (Bool × ℕ)) (g g' : ℝ → ℝ) (T T' : ℝ) (k k' K : Mat n → (E.V →L[ℂ] E.V)), IsBump g T → IsBump g' T' → IsKer μ E w g k → IsKer μ E w' g' k' → IsKer μ E (w ++ w') (gconv g g') K → ∀ y ∈ GLs n, conv μ E k k' y = K y := by
  first | exact @GlobalTheory.CompanionTheory.WaveMult.conv_eq_of_isKer | exact GlobalTheory.CompanionTheory.WaveMult.conv_eq_of_isKer | (intros; apply GlobalTheory.CompanionTheory.WaveMult.conv_eq_of_isKer <;> assumption)
end _root_.GlobalTheory.T

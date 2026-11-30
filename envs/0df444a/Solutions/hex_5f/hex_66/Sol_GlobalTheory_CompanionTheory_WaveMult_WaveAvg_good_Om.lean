-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveAvg.good_Om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:52:33.715287+00:00
-- url     : https://prove2.me/submissions/e39190ef-f6b9-4a2f-bab8-0b4d09863d31

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d3.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenInvertibleMatrices
import Definitions.hex_b9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommute
import Definitions.hex_fe.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeReversal
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_7e.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveUniqOfWaveSpeed
import Definitions.hex_6f.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeAverageIsWave
import Theorems.hex_3e.hex_77.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveAvg_good_add
import Theorems.hex_d4.hex_d3.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveAvg_good_smul
import Theorems.hex_bf.hex_e9.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveAvg_good_gel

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WaveAvg
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [CompleteSpace V]
namespace GlobalTheory.CompanionTheory.WaveMult.WaveAvg
theorem _root_.solution : Good (Om (V := V) (n := n)) :=
  good_smul _ (good_add (good_gel _ _) (good_gel _ _))
end GlobalTheory.CompanionTheory.WaveMult.WaveAvg

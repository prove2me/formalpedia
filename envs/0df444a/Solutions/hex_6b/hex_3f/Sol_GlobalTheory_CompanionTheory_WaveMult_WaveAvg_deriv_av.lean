-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveAvg.deriv_av
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:00:51.283077+00:00
-- url     : https://prove2.me/submissions/c3fb6d9c-f726-43f1-8d9f-1e55cb49edd7

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d3.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenInvertibleMatrices
import Definitions.hex_b9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommute
import Definitions.hex_fe.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeReversal
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_7e.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveUniqOfWaveSpeed
import Definitions.hex_6f.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeAverageIsWave
import Theorems.hex_8c.hex_3e.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveAvg_av_smooth
import Theorems.hex_a7.hex_f4.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveAvg_av_fderiv
import Theorems.hex_47.hex_10.Thm_GlobalTheory_CompanionTheory_RCalc_isOpen_GLs
import Theorems.hex_28.hex_22.Thm_GlobalTheory_CompanionTheory_WaveAll_isOpen_GLs
import Theorems.hex_6c.hex_6b.Thm_GlobalTheory_CompanionTheory_WaveSpd_SmCalc_deriv_eq
import Theorems.hex_86.hex_af.Thm_GlobalTheory_CompanionTheory_WaveSpd_isOpen_GLs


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
theorem _root_.solution {U : ℝ → Mat n → V} {g : ℝ → ℝ} {T : ℝ} (hU : JS U) (hg : IsBump g T)
    (t : ℝ) {x : Mat n} (hx : x ∈ GLs n) :
    deriv (fun r => av g U r x) t = av g (fun s y => deriv (fun r => U r y) s) t x := by
  have hv : JS (av g U) := av_smooth hU hg
  refine (GlobalTheory.CompanionTheory.WaveSpd.SmCalc.deriv_eq GlobalTheory.CompanionTheory.WaveAll.isOpen_GLs hv t hx).trans
    ((av_fderiv hU hg t hx _).trans ?_)
  unfold av
  congr 1
  funext s
  exact congrArg (fun v => (g s : ℂ) • v)
    (GlobalTheory.CompanionTheory.WaveSpd.SmCalc.deriv_eq GlobalTheory.CompanionTheory.WaveAll.isOpen_GLs hU (t + s) hx).symm
end GlobalTheory.CompanionTheory.WaveMult.WaveAvg

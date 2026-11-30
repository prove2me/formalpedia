-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveZ.Good.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:49:25.134782+00:00
-- url     : https://prove2.me/submissions/2501c1c2-e456-456f-a6a8-3eafb8b6404c

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdEqFderiv
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpSmooth
import Definitions.hex_df.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWave
import Theorems.hex_78.hex_65.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveZ_time_differentiableAt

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WaveZ
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveMult.WaveZ
namespace Good
theorem _root_.solution {Φ : (Mat n → V) → (Mat n → V)} (c : ℂ) (h : Good Φ) :
    Good (fun f => c • Φ f) := by
  obtain ⟨s₁, c₁, d₁⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    exact (s₁ U hU).const_smul c
  · intro F F' hF x hx
    show c • Φ F x = c • Φ F' x
    rw [c₁ F F' hF x hx]
  · intro U hU t g hg
    have e₁ := GlobalTheory.CompanionTheory.WaveMult.WaveZ.time_differentiableAt (s₁ U hU) t hg
    exact ((e₁.hasDerivAt.const_smul c).deriv).trans (congrArg (c • ·) (d₁ U hU t g hg))
end Good
end GlobalTheory.CompanionTheory.WaveMult.WaveZ

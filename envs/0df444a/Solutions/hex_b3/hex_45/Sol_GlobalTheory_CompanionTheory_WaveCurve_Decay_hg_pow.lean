-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCurve.Decay.hg_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:15:36.573968+00:00
-- url     : https://prove2.me/submissions/a33a40e3-17bd-452a-b85f-098f4bf69b1c

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
import Definitions.hex_ae.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PaleyWienerDecay
import Theorems.hex_c7.hex_68.Thm_GlobalTheory_CompanionTheory_WaveCurve_Decay_ct_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ZeroAtInfty ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve GlobalTheory.CompanionTheory.WaveCurve.Decay
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.WaveCurve
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))
namespace GlobalTheory.CompanionTheory.WaveCurve.Decay
theorem _root_.solution {g : ℝ → ℝ} (h : Tst g) (c : ℝ) (m : ℕ) :
    ∃ ψ, Tst ψ ∧ ∀ y : ℝ, (y : ℂ) ^ m * hg c g y = (cut c y : ℂ) * ct ψ y := by
  obtain ⟨ψ, hψ, e⟩ := ct_pow m h
  refine ⟨ψ, hψ, fun y => ?_⟩
  rw [← e]
  show (y : ℂ) ^ m * ((cut c y : ℂ) * ct g y) = _
  ring
end GlobalTheory.CompanionTheory.WaveCurve.Decay

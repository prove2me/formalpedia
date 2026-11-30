-- Prove2me | solution 1 for GlobalTheory.GaussMean.Trunc.isDens_prodFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:19:36.491595+00:00
-- url     : https://prove2.me/submissions/944c1a57-dfb0-4def-96ce-d07361d85f23

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities
import Theorems.hex_d0.hex_30.Thm_GlobalTheory_GaussMean_Trunc_setIntegral_eq
import Theorems.hex_53.hex_0b.Thm_GlobalTheory_GaussMean_Trunc_continuousAt_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Trunc
open GlobalTheory.GaussMean.Density
namespace GlobalTheory.GaussMean.Trunc
theorem _root_.solution {g : ℝ → ℝ} (hc : Continuous g) (h0 : ∀ r, 0 ≤ g r) (h1 : ∀ r, g r ≤ Real.exp (-r))
    {n : ℕ} (ε : Fin (n + 1) → Bool) : IsDens ε (prodFun g) (dens g ε) :=
  ⟨fun _ ht => (continuousAt_dens hc h0 h1 ε ht).continuousWithinAt,
    fun _ hS _ => setIntegral_eq hc h0 h1 ε hS.measurableSet⟩
end GlobalTheory.GaussMean.Trunc

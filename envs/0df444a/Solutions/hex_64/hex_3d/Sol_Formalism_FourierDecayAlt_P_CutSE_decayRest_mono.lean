-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.decayRest_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:09:29.077438+00:00
-- url     : https://prove2.me/submissions/bb1da4ef-6718-406b-914f-7cf44ed7f1cd

import Definitions.hex_22.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPCompactOfSquareDensity
import Definitions.hex_04.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelOneSquareIntegrableGeneral
import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution {n : ℕ} {C C' : ℝ} {Dd : ℂ → ℂ} (h : C ≤ C') (hD : DecayRest n C Dd) :
    DecayRest n C' Dd := by
  obtain ⟨h1, h2, h3, h4⟩ := hD
  have hp : ∀ s : ℂ, 0 ≤ (1 + ‖s‖) ^ (-((n : ℝ) + 3)) := fun s => Real.rpow_nonneg (by positivity) _
  exact ⟨h1, h2, fun s => (h3 s).trans (mul_le_mul_of_nonneg_right h (hp s)),
    fun s => (h4 s).trans (mul_le_mul_of_nonneg_right h (hp s))⟩
end Formalism.FourierDecayAlt.P.CutSE

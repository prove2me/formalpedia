-- Prove2me | solution 1 for GlobalTheory.GaussMean.Trunc.continuous_prodFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:53:52.451985+00:00
-- url     : https://prove2.me/submissions/51fcc991-72ad-4f98-af01-59a7b355733e

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities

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
variable {g : ℝ → ℝ} (hc : Continuous g) (h0 : ∀ r, 0 ≤ g r) (h1 : ∀ r, g r ≤ Real.exp (-r))
include hc
namespace GlobalTheory.GaussMean.Trunc
theorem _root_.solution (n : ℕ) : Continuous (prodFun g : (Fin n → ℂ) → ℝ) := by
  unfold prodFun; fun_prop
end GlobalTheory.GaussMean.Trunc

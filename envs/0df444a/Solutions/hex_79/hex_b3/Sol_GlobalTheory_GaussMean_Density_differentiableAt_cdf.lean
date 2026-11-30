-- Prove2me | solution 1 for GlobalTheory.GaussMean.Density.differentiableAt_cdf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:51:33.041204+00:00
-- url     : https://prove2.me/submissions/f803d6c5-eca3-4ba0-94be-d99fe93eb90a

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Theorems.hex_62.hex_0c.Thm_GlobalTheory_GaussMean_Density_hasDerivAt_cdf_succ
import Theorems.hex_2d.hex_7e.Thm_GlobalTheory_GaussMean_Density_cdf_zero_eventually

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
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Density
namespace GlobalTheory.GaussMean.Density
theorem _root_.solution : ∀ {n : ℕ} (ε : Fin n → Bool) {t : ℝ}, t ≠ 0 → DifferentiableAt ℝ (cdf ε) t
  | 0, ε, _, ht => (differentiableAt_const _).congr_of_eventuallyEq (cdf_zero_eventually ε ht)
  | _ + 1, ε, _, ht => (hasDerivAt_cdf_succ ε 0 (solution _ ht).continuousAt).differentiableAt
end GlobalTheory.GaussMean.Density

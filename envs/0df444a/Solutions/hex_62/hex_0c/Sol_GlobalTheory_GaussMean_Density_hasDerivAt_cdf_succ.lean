-- Prove2me | solution 1 for GlobalTheory.GaussMean.Density.hasDerivAt_cdf_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:42:03.361258+00:00
-- url     : https://prove2.me/submissions/32d00473-d798-4bb5-9c58-6244fc8ccb1b

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Theorems.hex_a4.hex_f0.Thm_GlobalTheory_GaussMean_Density_hasDerivAt_expAvg
import Theorems.hex_93.hex_51.Thm_GlobalTheory_GaussMean_Density_cdf_mono
import Theorems.hex_a2.hex_78.Thm_GlobalTheory_GaussMean_Density_abs_cdf_le
import Theorems.hex_52.hex_2b.Thm_GlobalTheory_GaussMean_Density_cdf_succ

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
theorem _root_.solution {n : ℕ} (ε : Fin (n + 1) → Bool) (a : Fin (n + 1)) {t : ℝ}
    (hc : ContinuousAt (cdf fun i => ε (a.succAbove i)) t) :
    HasDerivAt (cdf ε) (Real.pi * (sgn ℝ (ε a) * (cdf (fun i => ε (a.succAbove i)) t -
      expAvg (cdf fun i => ε (a.succAbove i)) (sgn ℝ (ε a)) t))) t := by
  rw [funext (cdf_succ ε a)]
  exact (hasDerivAt_expAvg (cdf_mono _).measurable (abs_cdf_le _) (ε a) hc).const_mul _
end GlobalTheory.GaussMean.Density

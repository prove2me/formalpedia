-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_isBoundedPotForm_mono_aab1a09df1dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:05:49.507222+00:00
-- url     : https://prove2.me/submissions/3fc7808d-d61f-47e3-8ad4-171829bb4555

import Mathlib
import Definitions.hex_bc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLog
import Definitions.hex_ef.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StBoundingKaehler
import Definitions.hex_d4.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TailDimZero
import Definitions.hex_0f.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_LinearWeights
import Definitions.hex_91.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TailBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
variable {D : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {A : FinHolAtlas D X} {Yo : Set X} {r : X → ℝ}
    (hr : ∀ x ∈ Yo, Real.exp 1 ≤ r x) {Om : KaehlerForm A} {C₁ C₁' : ℝ} (hC : C₁ ≤ C₁')
    {th : LocPot X} {u : X → ℝ} (hT : IsBoundedPotForm A Yo r Om C₁ th u) :
    IsBoundedPotForm A Yo r Om C₁' th u :=
  { hT with
    le_u := fun x hx => by
      have h0 : 0 ≤ Real.log (r x) := Real.log_nonneg (le_trans (by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith) (hr x hx))
      have := mul_le_mul_of_nonneg_right hC h0
      have := hT.le_u x hx
      linarith }
end GroundTheory.Heights₂.Heights.AnalyticLimit

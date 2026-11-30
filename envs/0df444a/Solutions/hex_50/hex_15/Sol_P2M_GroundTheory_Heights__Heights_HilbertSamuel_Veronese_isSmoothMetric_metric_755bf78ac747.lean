-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_isSmoothMetric_metric_755bf78ac747
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:26:31.664245+00:00
-- url     : https://prove2.me/submissions/94b60f27-a8be-4727-b7b4-6cbc8923e0e1

import Mathlib
import Definitions.hex_66.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeronese
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
import Theorems.hex_84.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isSmoothMetric_fs_21e0570fe462


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory
open scoped ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.Veronese
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.Veronese
theorem _root_.solution (D : ℕ) : IsSmoothMetric (metric D) := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (scale D) :=
    contDiff_pi.2 fun q => contDiff_const.mul (contDiff_apply ℝ ℂ q)
  exact (ProjLine.isSmoothMetric_fs (J := Ix (Idx D))).comp hs.contDiffOn fun z hz => scale_ne_zero hz
end GroundTheory.Heights₂.Heights.HilbertSamuel.Veronese

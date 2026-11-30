-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceLevelSet_contDiff_smooth_9d83670dea3e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:52:07.207767+00:00
-- url     : https://prove2.me/submissions/bba32ce4-b367-48f1-b357-2ec28cdb32bf

import Mathlib
import Definitions.hex_cc.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
import Definitions.hex_f6.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSetSmooth
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_ea.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLevelSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceLevelSet
namespace GroundTheory.Heights₂.Heights.SliceLevelSet
theorem _root_.solution {a : ℝ → ℝ} (ha : Continuous a) (k : ℕ) : ContDiff ℝ ∞ (smooth a k) :=
  (moll k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (moll k).contDiff_normed ha.locallyIntegrable
end GroundTheory.Heights₂.Heights.SliceLevelSet

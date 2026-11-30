-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_continuous_conjPt__12db1551c9a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:29:05.112135+00:00
-- url     : https://prove2.me/submissions/1c58f916-2bf0-49b6-8899-847d33b9b638

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
import Theorems.hex_10.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_CP_continuous_conj_d9f653ebea3f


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
theorem _root_.solution : Continuous (conjPt : (J → ℂ) → J → ℂ) :=
  continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure

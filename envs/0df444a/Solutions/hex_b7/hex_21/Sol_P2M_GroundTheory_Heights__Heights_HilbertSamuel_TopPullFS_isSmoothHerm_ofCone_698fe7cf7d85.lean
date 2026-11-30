-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopPullFS_isSmoothHerm_ofCone_698fe7cf7d85
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:31:40.494478+00:00
-- url     : https://prove2.me/submissions/ea77f894-8479-4169-bc8d-d3574c3eb158

import Mathlib
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_02.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameImage
import Definitions.hex_74.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameGraphDeg
import Definitions.hex_aa.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FirstPointNeSecondPoint
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_3a.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTopPullFS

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TopPullFS
variable {κ : Type} [Fintype κ] {D : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TopPullFS
theorem _root_.solution {m : ConeMetric ℂ (Ix κ)} (hm : IsSmoothMetric m) :
    IsSmoothHerm (HermLine.ofCone m) := by
  refine hm.mono fun z hz => ?_
  obtain ⟨i, hi⟩ := hz ()
  exact fun h0 => hi (congrFun h0 _)
end GroundTheory.Heights₂.Heights.HilbertSamuel.TopPullFS

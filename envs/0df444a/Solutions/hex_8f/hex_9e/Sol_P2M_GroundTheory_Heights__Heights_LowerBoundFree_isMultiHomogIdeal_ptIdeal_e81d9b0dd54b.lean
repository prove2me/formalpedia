-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomogIdeal_ptIdeal_e81d9b0dd54b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:14:56.566412+00:00
-- url     : https://prove2.me/submissions/1c820451-aa67-450a-82b9-a0b47e04a45c

import Mathlib
import Definitions.hex_32.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_StatementsMuMetric
import Definitions.hex_f4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PPtsIntegralPoints
import Definitions.hex_b7.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitDegree
import Definitions.hex_24.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ConservationDegreeFormOfExistence
import Definitions.hex_d2.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample
import Theorems.hex_a7.hex_18.Thm_P2M_GroundTheory_Heights__Heights_OrbitCurve_isMultiHomogIdeal_orbitIdeal_5ad0b5ef0050


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo Line
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution : IsMultiHomogIdeal ptIdeal :=
  OrbitCurve.isMultiHomogIdeal_orbitIdeal samplePoint
end GroundTheory.Heights₂.Heights.LowerBoundFree

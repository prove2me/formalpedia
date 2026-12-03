-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HeightAsIntersection_of_chart_and_centre_73376dcc3ebe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:35:31.153928+00:00
-- url     : https://prove2.me/submissions/c2a6805a-2dc1-4c3e-99f3-ff76af67564c

import Mathlib
import Definitions.hex_76.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightAssemblyFull
import Definitions.hex_fd.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitDegreeRatio
import Definitions.hex_84.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitLocalSum
import Definitions.hex_0a.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCenterZero
import Definitions.hex_91.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitConjSum
import Definitions.hex_20.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightAssemblyClosed
import Theorems.hex_f7.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_of_orbit_parts_9a4818756f81
import Theorems.hex_b0.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_proof_9d47be4786fd
import Theorems.hex_13.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HeightRecR_proof_a841a96c8521
import Theorems.hex_87.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_OrbitArchSum_proof_14c23807f426
import Theorems.hex_45.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_OrbitCenterZero_proof_f29a9d7c5910
import Theorems.hex_92.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_OrbitConjSum_proof_c8390b6af435
import Theorems.hex_b7.hex_14.Thm_P2M_GroundTheory_Heights__Heights_OrbitDegreeRatio_proof_743727a467e5
import Theorems.hex_72.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_OrbitDivVertical_proof_66147d14edd8
import Theorems.hex_3d.hex_af.Thm_P2M_GroundTheory_Heights__Heights_OrbitFiniteSum_proof_20ad3bfa0b43
import Theorems.hex_e8.hex_58.Thm_P2M_GroundTheory_Heights__Heights_OrbitLocalSum_proof_7d04b33757f3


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
namespace GroundTheory.Heights₂.Heights
namespace HeightAsIntersection
theorem _root_.solution (hR : OrbitChartRing.Statement) (hM : OrbitChartMax.Statement)
    (hF : OrbitChartResidue.Statement) (hU : OrbitChartMult.Statement)
    (hP : LocalLengthPlaces.Statement) (hC : OrbitCenterChart.Statement)
    (hS : PlaceCentredSum.Statement) (hT : OrbitChartTerm.Statement)
    (hLe : OrbitCenterLe.Statement) (hIff : OrbitCenterMemIff.Statement)
    (hDiv : OrbitCenterDivSupp.Statement) : HeightAsIntersection.Statement :=
  HeightAsIntersection.of_orbit_parts OrbitDegreeRatio.proof
    (OrbitLocalSum.proof hR hM hF hU hP hC hS hT) (OrbitCenterZero.proof hLe hIff hDiv)
    OrbitConjSum.proof
end HeightAsIntersection
end GroundTheory.Heights₂.Heights

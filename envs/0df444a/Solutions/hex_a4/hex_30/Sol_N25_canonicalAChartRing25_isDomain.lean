-- Prove2me | solution 1 for N25.canonicalAChartRing25_isDomain
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:37:32.388855+00:00
-- url     : https://prove2.me/submissions/3cf9b6c4-7b03-47a3-bd28-200f38992472

import Mathlib
import Definitions.hex_0f.hex_3d.Def_N25_CanonicalAChartTower
import Theorems.hex_22.hex_b9.Thm_N25_canonicalAChartToTower25_coordinate
import Definitions.hex_99.hex_e7.Def_N25_CanonicalProjectiveCharts
import Definitions.hex_d0.hex_62.Def_N25_CanonicalChartDehomogenization
import Definitions.hex_c7.hex_70.Def_N25_CanonicalProjectivePrincipalOpen
import Theorems.hex_bc.hex_fe.Thm_N25_canonicalOpenChartRing25C_isDomain
import Definitions.hex_b0.hex_09.Def_N25_UnitPlaneFieldPointLiftOverField
import Definitions.hex_bd.hex_16.Def_N25_CanonicalOpenChart
import Definitions.hex_c7.hex_cb.Def_N25_UnitPlaneAlgebraOverRing
import Definitions.hex_7f.hex_07.Def_N25_BirationalIdentities
import Definitions.hex_b7.hex_a3.Def_N25_CanonicalOpenAlgebraOverRing
import Definitions.hex_e5.hex_6a.Def_N25_CanonicalPrincipalOpenChart
import Definitions.hex_61.hex_f0.Def_N25_CanonicalAChartTowerEquiv
import Theorems.hex_b9.hex_2a.Thm_N25_canonicalAChartToOpen25_injective

/-! Integrality of the literal normalized canonical chart. -/
noncomputable section

namespace N25

variable (K : Type*) [Field K]

/-- The literal A=1 canonical affine chart is a domain over every field. -/
theorem _root_.solution : IsDomain (CanonicalAChartRing25 K) := by
  letI := canonicalOpenChartRing25C_isDomain (K := K)
  exact Function.Injective.isDomain
    (algebraMap (CanonicalAChartRing25 K) (CanonicalOpenChartRing25 K))
    (canonicalAChartToOpen25_injective K)

end N25

-- Prove2me | solution 1 for N25.canonicalAChartOpenElement25_isRegular
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:37:31.026039+00:00
-- url     : https://prove2.me/submissions/36d437b0-ce56-4b78-b7b6-97b249d17e99

import Mathlib
import Theorems.hex_7f.hex_ba.Thm_N25_canonicalAChartTowerX25_isRegular
import Theorems.hex_d8.hex_e4.Thm_N25_canonicalAChartTowerZ25_isRegular
import Theorems.hex_f2.hex_20.Thm_N25_canonicalAChartTowerMultiplier25_isRegular
import Definitions.hex_0f.hex_3d.Def_N25_CanonicalAChartTower
import Theorems.hex_85.hex_34.Thm_N25_isRegular_map_ringEquiv
import Theorems.hex_22.hex_b9.Thm_N25_canonicalAChartToTower25_coordinate
import Theorems.hex_2e.hex_e9.Thm_N25_canonicalAChartTowerRingEquiv25_coordinate
import Theorems.hex_a8.hex_63.Thm_N25_canonicalAChartTowerRingEquiv25_multiplier
import Definitions.hex_99.hex_e7.Def_N25_CanonicalProjectiveCharts
import Definitions.hex_d0.hex_62.Def_N25_CanonicalChartDehomogenization
import Definitions.hex_c7.hex_70.Def_N25_CanonicalProjectivePrincipalOpen
import Definitions.hex_b0.hex_09.Def_N25_UnitPlaneFieldPointLiftOverField
import Definitions.hex_bd.hex_16.Def_N25_CanonicalOpenChart
import Definitions.hex_c7.hex_cb.Def_N25_UnitPlaneAlgebraOverRing
import Definitions.hex_7f.hex_07.Def_N25_BirationalIdentities
import Definitions.hex_b7.hex_a3.Def_N25_CanonicalOpenAlgebraOverRing
import Definitions.hex_e5.hex_6a.Def_N25_CanonicalPrincipalOpenChart
import Definitions.hex_61.hex_f0.Def_N25_CanonicalAChartTowerEquiv

/-! Integrality of the literal normalized canonical chart. -/
noncomputable section

namespace N25

variable (K : Type*) [Field K]

/-- The localization denominator is regular in the actual affine-coordinate quotient. -/
theorem _root_.solution :
    IsRegular (canonicalAChartOpenElement25 K) := by
  have hxT : IsRegular (canonicalAChartTowerCoordinate25 K 0) :=
    canonicalAChartTowerX25_isRegular K
  have hzT : IsRegular (canonicalAChartTowerCoordinate25 K 2) :=
    canonicalAChartTowerZ25_isRegular K
  have hx := isRegular_map_ringEquiv (canonicalAChartTowerRingEquiv25 K) hxT
  have hz := isRegular_map_ringEquiv (canonicalAChartTowerRingEquiv25 K) hzT
  rw [canonicalAChartTowerRingEquiv25_coordinate] at hx hz
  have hB := isRegular_map_ringEquiv (canonicalAChartTowerRingEquiv25 K)
    (canonicalAChartTowerMultiplier25_isRegular K)
  rw [canonicalAChartTowerRingEquiv25_multiplier] at hB
  exact (hx.mul hz).mul hB

end N25

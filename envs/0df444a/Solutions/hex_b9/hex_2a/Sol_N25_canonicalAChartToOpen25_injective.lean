-- Prove2me | solution 1 for N25.canonicalAChartToOpen25_injective
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:37:31.704419+00:00
-- url     : https://prove2.me/submissions/e465b87d-5c23-4cd4-9965-ea1b79908b5f

import Mathlib
import Definitions.hex_0f.hex_3d.Def_N25_CanonicalAChartTower
import Theorems.hex_22.hex_b9.Thm_N25_canonicalAChartToTower25_coordinate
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
import Theorems.hex_95.hex_3a.Thm_N25_canonicalAChartOpenElement25_isRegular

/-! Integrality of the literal normalized canonical chart. -/
noncomputable section

namespace N25

variable (K : Type*) [Field K]

/-- The affine coordinate ring injects into its actual integral principal open. -/
theorem _root_.solution :
    Function.Injective (algebraMap (CanonicalAChartRing25 K) (CanonicalOpenChartRing25 K)) := by
  apply IsLocalization.injectiveₛ (M := Submonoid.powers (canonicalAChartOpenElement25 K))
    (CanonicalOpenChartRing25 K)
  rintro s ⟨n, rfl⟩
  exact (canonicalAChartOpenElement25_isRegular K).pow n

end N25

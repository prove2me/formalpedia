-- Prove2me | solution 1 for N25.canonicalProjPrincipalOpen25_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:40:51.957311+00:00
-- url     : https://prove2.me/submissions/ca374027-8b48-4204-a876-261d38644c4e

import Mathlib
import Definitions.hex_92.hex_3a.Def_N25_CanonicalSchemeFunctionField
import Theorems.hex_bc.hex_fe.Thm_N25_canonicalOpenChartRing25C_isDomain
import Definitions.hex_b0.hex_09.Def_N25_UnitPlaneFieldPointLiftOverField
import Definitions.hex_bd.hex_16.Def_N25_CanonicalOpenChart
import Definitions.hex_c7.hex_cb.Def_N25_UnitPlaneAlgebraOverRing
import Definitions.hex_7f.hex_07.Def_N25_BirationalIdentities
import Definitions.hex_b7.hex_a3.Def_N25_CanonicalOpenAlgebraOverRing
import Definitions.hex_99.hex_e7.Def_N25_CanonicalProjectiveCharts
import Definitions.hex_d0.hex_62.Def_N25_CanonicalChartDehomogenization
import Definitions.hex_c7.hex_70.Def_N25_CanonicalProjectivePrincipalOpen
import Definitions.hex_e5.hex_6a.Def_N25_CanonicalPrincipalOpenChart
import Definitions.hex_7e.hex_d5.Def_N25_CanonicalConePolynomial
import Theorems.hex_a4.hex_0c.Thm_N25_canonicalConeToTower25_coordinate
import Theorems.hex_c9.hex_68.Thm_N25_canonicalConeBoundaryMap25_A
import Definitions.hex_e0.hex_87.Def_N25_CanonicalConeTower
import Definitions.hex_2a.hex_47.Def_N25_CanonicalConeBoundary
import Definitions.hex_8d.hex_1d.Def_N25_CanonicalConeTowerEquiv
import Definitions.hex_0f.hex_3d.Def_N25_CanonicalAChartTower
import Theorems.hex_22.hex_b9.Thm_N25_canonicalAChartToTower25_coordinate
import Definitions.hex_61.hex_f0.Def_N25_CanonicalAChartTowerEquiv
import Mathlib.AlgebraicGeometry.Properties
import Definitions.hex_47.hex_5a.Def_N25_CanonicalProjectiveGenericPoint

/-! The principal-open germ identifies the actual scheme field with the literal fraction field. -/
noncomputable section

universe u

namespace N25

open AlgebraicGeometry CategoryTheory

variable (K : Type u) [Field K]

/-- The integral plane-open algebra supplies nonemptiness over every coefficient field. -/
theorem _root_.solution : Nonempty (canonicalProjPrincipalOpen25 K) := by
  letI : IsDomain (CanonicalOpenChartRing25 K) := canonicalOpenChartRing25C_isDomain
  let t : PrimeSpectrum (CanonicalProjPrincipalRing25 K) :=
    PrimeSpectrum.comap (canonicalPrincipalOpenAlgEquiv25 K).symm.toRingHom ⟨⊥, inferInstance⟩
  let f := Proj.awayι (canonicalConePiece25 K) (canonicalConePrincipalElement25 K)
    (canonicalConePrincipalElement25_mem K) (by decide : 0 < (5 : ℕ))
  refine ⟨⟨f.base t, ?_⟩⟩
  have ht : f.base t ∈ f.opensRange := ⟨t, rfl⟩
  simpa only [f, Proj.opensRange_awayι, canonicalProjPrincipalOpen25] using ht

variable [IsIntegral (CanonicalProjectiveCurve25 K)]

end N25

namespace N25

open AlgebraicGeometry CategoryTheory

end N25

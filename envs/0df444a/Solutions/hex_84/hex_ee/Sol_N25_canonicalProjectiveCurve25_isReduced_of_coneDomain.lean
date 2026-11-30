-- Prove2me | solution 1 for N25.canonicalProjectiveCurve25_isReduced_of_coneDomain
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:39:07.921205+00:00
-- url     : https://prove2.me/submissions/16ce2c19-9ced-492d-a19f-ca6451233d7c

import Mathlib
import Definitions.hex_99.hex_e7.Def_N25_CanonicalProjectiveCharts
import Definitions.hex_d0.hex_62.Def_N25_CanonicalChartDehomogenization
import Definitions.hex_c7.hex_70.Def_N25_CanonicalProjectivePrincipalOpen
import Definitions.hex_b0.hex_09.Def_N25_UnitPlaneFieldPointLiftOverField
import Definitions.hex_bd.hex_16.Def_N25_CanonicalOpenChart
import Definitions.hex_c7.hex_cb.Def_N25_UnitPlaneAlgebraOverRing
import Definitions.hex_7f.hex_07.Def_N25_BirationalIdentities
import Definitions.hex_b7.hex_a3.Def_N25_CanonicalOpenAlgebraOverRing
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

/-! Reducedness and irreducibility of the literal Proj from its homogeneous cone. -/

noncomputable section

universe u

namespace N25

open AlgebraicGeometry HomogeneousLocalization

variable (K : Type u) [Field K]

/-- Localizing a reduced cone and passing to degree zero preserves reducedness. -/
theorem _root_.solution [IsDomain (CanonicalConeRing25 K)] :
    AlgebraicGeometry.IsReduced (CanonicalProjectiveCurve25 K) := by
  let U := (Proj.affineOpenCover (canonicalConePiece25 K)).openCover
  haveI (i : U.I₀) : AlgebraicGeometry.IsReduced (U.X i) := by
    change AlgebraicGeometry.IsReduced
      (Spec (CommRingCat.of (Away (canonicalConePiece25 K) (i.2 : CanonicalConeRing25 K))))
    letI : _root_.IsReduced (Away (canonicalConePiece25 K) (i.2 : CanonicalConeRing25 K)) :=
      isReduced_of_injective
        (algebraMap (Away (canonicalConePiece25 K) (i.2 : CanonicalConeRing25 K))
          (Localization.Away (i.2 : CanonicalConeRing25 K))) (HomogeneousLocalization.val_injective _)
    infer_instance
  exact AlgebraicGeometry.IsReduced.of_openCover (CanonicalProjectiveCurve25 K) U

end N25

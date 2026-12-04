-- Prove2me | solution 1 for ModelDimension.Near.chart_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:43:09.332394+00:00
-- url     : https://prove2.me/submissions/e98973ff-340c-42fa-9089-08d2d90ccbb2

import Mathlib
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_61.hex_29.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_DualMapRComp
import Theorems.hex_97.hex_95.Thm_ModelDimension_Near_spMap_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
namespace ModelDimension.Near
theorem _root_.solution {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) {B : Type} [CommRing B] {f g : Γ(X, U) →+* B}
    (h : spMap f ≫ hU.fromSpec = spMap g ≫ hU.fromSpec) : f = g :=
  spMap_inj ((cancel_mono hU.fromSpec).1 h)
end ModelDimension.Near

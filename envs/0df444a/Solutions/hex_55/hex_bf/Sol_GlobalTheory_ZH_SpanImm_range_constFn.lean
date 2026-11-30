-- Prove2me | solution 1 for GlobalTheory.ZH.SpanImm.range_constFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:45:05.039016+00:00
-- url     : https://prove2.me/submissions/d095ebc2-6561-4963-97d8-c9501b028ac1

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionBySectionsOfSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.SpanImm
namespace GlobalTheory.ZH.SpanImm
theorem _root_.solution {k : Type} [CommRing k] {X : Scheme.{0}} (p : X ⟶ Sp k) (U : X.Opens) :
    Set.range (constFn p U) = Set.range (p.appLE ⊤ U le_top).hom := by
  have hs := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2
  exact hs.range_comp (p.appLE ⊤ U le_top).hom
end GlobalTheory.ZH.SpanImm

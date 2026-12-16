-- Prove2me | solution 1 for GlobalTheory.LatSumCmp.defCoord_sub
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:46:01.059058+00:00
-- url     : https://prove2.me/submissions/7cdcfea8-b6ee-44e3-92fa-ff971071f130

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscCmUniformization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
  IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum polydisc defCoord cWt)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatSumCmp
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
theorem solution (φ : I → E →+* ℂ) (z : I → ℂ) (x x' : E) (i : I) :
    defCoord φ z (x - x') i = defCoord φ z x i - defCoord φ z x' i := by
  simp only [GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates.defCoord, map_sub]
  ring

-- Prove2me | solution 1 for GlobalTheory.SqZeroSummand.smul_top_eq_sup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:06:47.599753+00:00
-- url     : https://prove2.me/submissions/265f0c15-9a96-4d4c-a36b-0507e62a831d

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsComplOfAgreeModSqZeroIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqZeroSummand
variable {R : Type} [CommRing R] (I : Ideal R) {C : Type 1} [AddCommGroup C] [Module R C]
theorem solution {P Q : Submodule R C} (h : IsCompl P Q) :
    I • (⊤ : Submodule R C) = I • P ⊔ I • Q := by
  rw [← Submodule.smul_sup, h.sup_eq_top]

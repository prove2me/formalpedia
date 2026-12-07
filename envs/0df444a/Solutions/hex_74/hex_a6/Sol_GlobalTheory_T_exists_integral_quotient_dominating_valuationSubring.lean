-- Prove2me | solution 1 for GlobalTheory.T.exists_integral_quotient_dominating_valuationSubring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:45.624203+00:00
-- url     : https://prove2.me/submissions/946216ac-fa5f-44dd-a405-0eb128e50f45

import Mathlib
import Definitions.hex_3c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralQuotientDominatingValuationSubring
import Mathlib
import Definitions.hex_ee.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyTorusExtensionOfIsAlgClosed
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_32.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralQuotientDominatingValuationSubringStatement
import Theorems.hex_a3.hex_79.Thm_GlobalTheory_DomValInt_exists_integral_quotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (F : Type) [Field F]
    [Algebra (FractionRing W) F] [Algebra.IsAlgebraic (FractionRing W) F] [Algebra W F]
    [IsScalarTower W (FractionRing W) F] (O : ValuationSubring F),
    (∀ w : W, algebraMap W F w ∈ O) → (∀ w ∈ maximalIdeal W, algebraMap W F w ∈ O.nonunits) →
    ∀ x ∈ O, ∃ s t : F, IsIntegral W s ∧ IsIntegral W t ∧ O.valuation s = 1 ∧ s * x = t := by
  first | exact @GlobalTheory.DomValInt.exists_integral_quotient | exact GlobalTheory.DomValInt.exists_integral_quotient | (intros; apply GlobalTheory.DomValInt.exists_integral_quotient <;> assumption)
end _root_.GlobalTheory.T

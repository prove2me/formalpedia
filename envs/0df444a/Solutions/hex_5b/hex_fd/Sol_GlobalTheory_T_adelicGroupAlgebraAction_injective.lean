-- Prove2me | solution 1 for GlobalTheory.T.adelicGroupAlgebraAction_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:07:33.154486+00:00
-- url     : https://prove2.me/submissions/711fb90e-d378-4bfc-ae4b-e0790b77657c

import Mathlib
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicGroupAlgebraActionInjective
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_99.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicGroupAlgebraActionInjectiveStatement
import Theorems.hex_c9.hex_d3.Thm_GlobalTheory_LKGeo_actOn_rep_afP_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), Function.Injective (actOn L.rep (AfP p)) := by
  first | (exact @GlobalTheory.LKGeo.actOn_rep_afP_injective) | (exact GlobalTheory.LKGeo.actOn_rep_afP_injective) | (intros; apply GlobalTheory.LKGeo.actOn_rep_afP_injective  <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.InertContent.sum_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:00:39.107358+00:00
-- url     : https://prove2.me/submissions/eb05b515-98f8-4aee-b96c-eda2c6bd9e29

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_b4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlowProgrammeBoundsAndLowLevelOptimumStatement
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodIntegerPlanLowLevelsBoundStatement
import Definitions.hex_e5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeValueLePlanBlocksStatement
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeDepthContentBoundProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
open GlobalTheory GlobalTheory.InertContent
namespace GlobalTheory.InertContent
theorem _root_.solution (P : RF.Par) (Z : Finset P.Pl) (hZ : RF.IsReps P Z) (g : P.Pl → ℝ) :
    ∑ z ∈ Z, ∑ a : ZMod P.d, g (P.pos z a.val) = ∑ z, g z := by
  classical
  rw [← Finset.sum_product' (s := Z) (t := Finset.univ) (f := fun z (a : ZMod P.d) => g (P.pos z a.val))]
  refine Finset.sum_bij (fun p _ => P.pos p.1 p.2.val) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro p hp q hq h
    obtain ⟨r, -, hr⟩ := hZ (P.pos q.1 q.2.val)
    rw [hr p ⟨(Finset.mem_product.1 hp).1, h⟩, hr q ⟨(Finset.mem_product.1 hq).1, rfl⟩]
  · intro z _
    obtain ⟨r, hr, -⟩ := hZ z
    exact ⟨r, Finset.mem_product.2 ⟨hr.1, Finset.mem_univ _⟩, hr.2⟩
end GlobalTheory.InertContent

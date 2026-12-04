-- Prove2me | solution 1 for GlobalTheory.ColNorms.Unfold.relIndex_le_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:11:23.319479+00:00
-- url     : https://prove2.me/submissions/11487cc0-9b03-47b5-8d91-bb2eb61943a3

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_2c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantFourth
import Definitions.hex_f4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSecondStatement
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumModGPeriodValues
import Definitions.hex_b1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantFifth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.Unfold
open GlobalTheory.TopStep GlobalTheory.LastSteps GlobalTheory.PadicUnfold GlobalTheory.PadicUnfold.Period
namespace GlobalTheory.ColNorms.Unfold
theorem _root_.solution {G T : Type} [Group G] [Finite T] (H M : Subgroup G) (f : G → T)
    (hf : ∀ a ∈ M, ∀ b ∈ M, f a = f b → a⁻¹ * b ∈ H) : H.relIndex M ≤ Nat.card T := by
  refine Nat.card_le_card_of_injective (fun z : M ⧸ H.subgroupOf M => f z.out.1) fun z w h => ?_
  rw [← z.out_eq, ← w.out_eq]
  exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (hf _ z.out.2 _ w.out.2 h))
end GlobalTheory.ColNorms.Unfold

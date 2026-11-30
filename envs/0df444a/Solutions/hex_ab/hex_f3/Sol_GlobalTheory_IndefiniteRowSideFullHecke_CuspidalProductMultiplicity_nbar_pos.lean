-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity.nbar_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:46:03.589143+00:00
-- url     : https://prove2.me/submissions/b87e7983-1859-452f-92a0-269e0c0f1220

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity
open Formalism.L2.DIV NumberField
variable {E : Type} [Field E] [NumberField E]
open NumberField
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity
namespace _root_.GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity
theorem _root_.solution (Pg : Finset (_root_.Formalism.L2.DIV.Pl E)) (k : ℕ) :
    0 < _root_.GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity.nbar Pg k := by
  unfold _root_.GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity.nbar
  refine Finset.prod_pos fun PP _ => pow_pos ?_ k
  haveI := _root_.GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity.finite_kP PP
  haveI : Nonempty (_root_.Formalism.L2.DIV.kP PP) := ⟨0⟩
  exact Nat.card_pos
end _root_.GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity
end GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity

-- Prove2me | solution 1 for DeletionCode.CountingLemma.generatingSet_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:21:30.534619+00:00
-- url     : https://prove2.me/submissions/720d36c4-807d-47a6-b322-f3fcf0aa7651

import Definitions.hex_06.hex_c1.Def_DeletionCode_SignedRuleCount
import Definitions.hex_e1.hex_72.Def_DeletionCode_RuleSetGraph
import Definitions.hex_67.hex_f0.Def_DeletionCode_CountExponent
import Definitions.hex_a7.hex_d9.Def_DeletionCode_CountingLemma
import Theorems.hex_29.hex_76.Thm_DeletionCode_SignedRuleCount_generatingRuleSet_finite


set_option autoImplicit true
open DeletionCode DeletionCode.CountingLemma
open Windows HeaderRecovery GeneratingModel SignedSupport RuleReconstruction
open RuleSetGraph SignedRuleCount DescriptionCount CountExponent
namespace DeletionCode.CountingLemma
theorem _root_.solution (x : Letters) (n k ν R c : ℕ) (group : Fin ν → Fin R)
    (hν : 1 ≤ ν) (hx : KUnique x n k) :
    Finite {Q : RuleSet k // GeneratingSet x n k ν R c group Q} := by
  let : Finite {Q : RuleSet k // GeneratingRuleSet x n k ν R c group Q} :=
    generatingRuleSet_finite x n k ν R c group hν hx
  exact Finite.of_injective (generatingSetInclusion x n k ν R c group)
    (fun _ _ h => Subtype.ext (congrArg (fun Q : {Q : RuleSet k // GeneratingRuleSet x n k ν R c group Q} => Q.val) h))
end DeletionCode.CountingLemma

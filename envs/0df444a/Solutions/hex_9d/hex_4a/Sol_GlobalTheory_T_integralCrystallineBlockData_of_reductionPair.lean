-- Prove2me | solution 1 for GlobalTheory.T.integralCrystallineBlockData_of_reductionPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:42:38.719741+00:00
-- url     : https://prove2.me/submissions/fa26504c-d088-4635-b1a6-38765a4ed6f7

import Mathlib
import Definitions.hex_e7.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCrystallineBlockDataOfReductionPair
import Mathlib
import Definitions.hex_c4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBlock
import Definitions.hex_ba.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCrystallineBlockDataOfReductionPairStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_02.hex_b4.Thm_GlobalTheory_WachBlock_integralBlock_of_blockPair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.ExpFrame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (n t : ℕ) (J : (E →+* PadicAlgCl l) → Fin n → ℤ) (bot : (E →+* PadicAlgCl l) → ℤ), BlockPair E Ω l n t J bot → GlobalTheory.WachBlock.IntegralBlock E Ω l n t J bot := by
  first | exact @GlobalTheory.WachBlock.integralBlock_of_blockPair | exact GlobalTheory.WachBlock.integralBlock_of_blockPair | (intros; apply GlobalTheory.WachBlock.integralBlock_of_blockPair <;> assumption)
end _root_.GlobalTheory.T

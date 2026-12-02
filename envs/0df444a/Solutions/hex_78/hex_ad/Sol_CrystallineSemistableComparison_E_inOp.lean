-- Prove2me | solution 1 for CrystallineSemistableComparison.E.inOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:37:33.857831+00:00
-- url     : https://prove2.me/submissions/1dc71dd7-9b9a-4cb9-aa2d-d07a76fd26f8

import Mathlib
import Definitions.hex_d0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicProperties
import Definitions.hex_08.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNatural
import Definitions.hex_00.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValues
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_26.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EvExt
import Theorems.hex_ec.hex_75.Thm_GlobalTheory_EtC_SemiMap_op_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GlobalTheory.EtC
open CrystallineSemistableComparison CrystallineSemistableComparison.E
namespace CrystallineSemistableComparison.E
theorem _root_.solution : InOp := fun S R _ _ I J ρ E n α β h => GlobalTheory.EtC.SemiMap.op_spec ρ E n α β h
end CrystallineSemistableComparison.E

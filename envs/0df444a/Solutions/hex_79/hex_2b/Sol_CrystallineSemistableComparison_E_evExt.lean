-- Prove2me | solution 1 for CrystallineSemistableComparison.E.evExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:38:01.478088+00:00
-- url     : https://prove2.me/submissions/63359f3f-441e-4d39-9678-f39892fce118

import Mathlib
import Definitions.hex_d0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicProperties
import Definitions.hex_08.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNatural
import Definitions.hex_00.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValues
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_26.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EvExt
import Theorems.hex_da.hex_84.Thm_GlobalTheory_EtC_ev_basic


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
theorem _root_.solution : EvExt := fun R _ E I n α β =>
  ⟨(GlobalTheory.EtC.ev_basic R).2.2.1 α β, fun p s h U x =>
    let t := (GlobalTheory.EtC.ev_basic R).1 α β p s h U x; ⟨t.1, t.2.1, t.2.2.1⟩⟩
end CrystallineSemistableComparison.E

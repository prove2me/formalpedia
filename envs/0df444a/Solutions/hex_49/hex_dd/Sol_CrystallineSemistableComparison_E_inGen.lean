-- Prove2me | solution 1 for CrystallineSemistableComparison.E.inGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:58:34.105191+00:00
-- url     : https://prove2.me/submissions/4e5e310f-97bd-44ea-bac2-9aa468a5b4d1

import Mathlib
import Definitions.hex_a6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSurjectiveCechDescentCohomology
import Definitions.hex_58.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeZeroOfDvd
import Definitions.hex_00.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGenerated
import Definitions.hex_64.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSec
import Definitions.hex_62.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistResolutionPairingSpecAndCupUnique
import Definitions.hex_23.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistReductionResolutionMapGenerator
import Definitions.hex_f1.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplitting
import Definitions.hex_16.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddi
import Definitions.hex_26.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EvExt
import Definitions.hex_ef.hex_9e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_Inputs
import Theorems.hex_61.hex_2e.Thm_GlobalTheory_EtC_twist_sections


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
theorem _root_.solution : InGen := fun q _ i =>
  let t := GlobalTheory.EtC.twist_sections q i; ⟨t.2.1, t.2.2.1, t.2.2.2.2.1⟩
end CrystallineSemistableComparison.E

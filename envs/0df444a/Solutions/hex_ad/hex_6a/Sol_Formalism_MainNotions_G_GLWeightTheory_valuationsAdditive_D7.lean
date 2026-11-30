-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.valuationsAdditive_D7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:30:51.535229+00:00
-- url     : https://prove2.me/submissions/7c25d32b-a450-4522-aa48-42eae02050a0

import Definitions.hex_b9.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntryRestrictionMem
import Definitions.hex_00.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SumFinsuppAntidiagEqSumPiFinset
import Definitions.hex_01.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedModuleWeightLemmaPartB
import Theorems.hex_cf.hex_7f.Thm_Formalism_MainNotions_G_GLWeightTheory_generated_module_weight_lemma_part_b
import Theorems.hex_95.hex_18.Thm_Formalism_MainNotions_G_GLWeightTheory_valuations_additive_of_generated_weight_description


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) : ValuationsAdditive D := valuations_additive_of_generated_weight_description D generated_module_weight_lemma_part_b
end Formalism.MainNotions.G.GLWeightTheory

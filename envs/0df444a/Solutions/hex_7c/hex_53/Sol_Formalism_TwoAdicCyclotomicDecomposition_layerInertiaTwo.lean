-- Prove2me | solution 1 for Formalism.TwoAdicCyclotomicDecomposition.layerInertiaTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T13:36:14.278516+00:00
-- url     : https://prove2.me/submissions/63710779-2767-472f-a8cd-7f8c038a0b72

import Definitions.hex_0b.hex_ce.Def_Formalism_TameInertiaTowers_FinalGroup
import Definitions.hex_21.hex_8a.Def_Formalism_TameInertiaTowers_CentralOrderTwo_Galois
import Definitions.hex_34.hex_7c.Def_Formalism_TameInertiaTowers_CentralOrderTwo_ConjEqInvOfPowEqOne
import Definitions.hex_14.hex_8b.Def_Formalism_TameInertiaTowers_CentralOrderTwo_DecompositionSubgroupIndex
import Definitions.hex_e5.hex_e2.Def_Formalism_TameInertiaTowers_CentralOrderTwo_OddEqOneOfSubOneMem
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Theorems.hex_ba.hex_ef.Thm_Formalism_TwoAdicCyclotomicDecomposition_layerGalois
import Theorems.hex_d6.hex_10.Thm_Formalism_TwoAdicCyclotomicDecomposition_layerInertiaTwo_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.TwoAdicCyclotomicDecomposition
namespace Formalism.TwoAdicCyclotomicDecomposition
theorem _root_.solution : LayerInertiaTwo := layerInertiaTwo_of layerGalois
end Formalism.TwoAdicCyclotomicDecomposition

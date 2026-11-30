-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.chain_with_extension_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:52:25.822409+00:00
-- url     : https://prove2.me/submissions/f5ec818c-ee5e-4dd9-85d0-b00ecbbaad12

import Definitions.hex_8f.hex_63.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CompositeOfChainHolds
import Definitions.hex_34.hex_ce.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_SplitExt
import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
import Theorems.hex_b4.hex_fe.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_chain_with_extension_of_split
import Theorems.hex_60.hex_03.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_splitExt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution : ChainWithExtension := chain_with_extension_of_split splitExt
end Formalism.RepresentationBoundsCohomology.ringDataObjects

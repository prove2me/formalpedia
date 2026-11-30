-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.bcRank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:34:20.067842+00:00
-- url     : https://prove2.me/submissions/ffaf3434-4791-44aa-b0db-4cafb38570cb

import Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
import Definitions.hex_ae.hex_66.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_RingObjectsExist
import Definitions.hex_e2.hex_9c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DeltaRing
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_9e.hex_d8.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Density
import Definitions.hex_5d.hex_1d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CornerSimple
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_6c.hex_5d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_AbsIrrOfSpan
import Theorems.hex_aa.hex_0c.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_idem_normal_form
import Theorems.hex_9c.hex_ac.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_rank_map_conj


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
theorem _root_.solution : StatBcRank := by
  intro O _ _ F F' _ _ f f' d _ _ e he
  obtain ⟨P, Q, dd, hdd, hPQ, hQP, rfl⟩ := idem_normal_form e he
  rw [rank_map_conj f' P Q dd hdd hPQ hQP, rank_map_conj f P Q dd hdd hPQ hQP]
end Formalism.RepresentationBoundsCohomology.ringDataObjects

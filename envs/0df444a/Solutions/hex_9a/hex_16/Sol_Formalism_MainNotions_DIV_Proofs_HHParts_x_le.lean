-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.x_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:46:44.642061+00:00
-- url     : https://prove2.me/submissions/94872cf2-ef48-49a6-ad95-ba19dab16c20

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_fe.hex_09.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_le
import Theorems.hex_8c.hex_f0.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_x_le_k

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution (h : SizeK L) : L.sc.x ≤ szPol L := (x_le_k L h).trans (k_le L)
end Formalism.MainNotions.DIV.Proofs.HHParts

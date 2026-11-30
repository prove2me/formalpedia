-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.TT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:44:25.796228+00:00
-- url     : https://prove2.me/submissions/33bd79d5-a437-4584-9015-0707cfa3c882

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_67.hex_7a.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_le
import Theorems.hex_4c.hex_a8.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_eq
import Theorems.hex_c4.hex_0e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_delta1_le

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
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution (hTT : SizeTT L) : (D.host.TT.card : ℝ) ≤ szPol L := by
  refine hTT.2.trans (le_trans ?_ (f_le L))
  unfold szNst; rw [f_eq]
  have := delta1_le (L := L)
  have h0 : (0:ℝ) ≤ D.R.n := Nat.cast_nonneg _
  nlinarith
end Formalism.MainNotions.DIV.Proofs.HHParts

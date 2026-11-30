-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.sum_card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:44:43.599127+00:00
-- url     : https://prove2.me/submissions/57e7f6a7-b520-4bad-9c0a-33b108d3ef1c

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth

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
theorem _root_.solution {ι : Type*} (s : Finset ι) (g : ι → ℝ) (B : ℝ) (hB : 0 ≤ B) (hs : (s.card : ℝ) ≤ szPol L)
    (h : ∀ i ∈ s, g i ≤ B) : ∑ i ∈ s, g i ≤ szPol L * B :=
  (Finset.sum_le_card_nsmul s g B h).trans (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hs hB)
end Formalism.MainNotions.DIV.Proofs.HHParts

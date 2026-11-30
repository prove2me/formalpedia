-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.eta_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:54:06.771049+00:00
-- url     : https://prove2.me/submissions/43867992-562a-4606-bb93-252b80411f28

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_a7.hex_b3.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_n_pos
import Theorems.hex_4c.hex_a8.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_eq
import Theorems.hex_59.hex_e8.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_one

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
theorem _root_.solution (hN : SizeN L) (hK : SizeK L) (hEta : SizeEta L) : L.etaSz ≤ L.sc.b := by
  refine hEta.2.1.trans (div_le_self (by linarith [one_le_b L]) ?_)
  have ht : (1:ℝ) ≤ D.R.t := L.t_win.1
  have hf : (1:ℝ) ≤ D.R.f := by rw [f_eq]; linarith [n_pos hN]
  have hk := k_one hK
  have h1 : (1:ℝ) ≤ (D.R.t : ℝ) ^ 3 := one_le_pow₀ ht
  have h2 : (1:ℝ) ≤ (D.R.k : ℝ) ^ 3 := one_le_pow₀ hk
  calc (1:ℝ) = 1 * 1 * 1 := by ring
    _ ≤ (D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3 := by gcongr
end Formalism.MainNotions.DIV.Proofs.HHParts

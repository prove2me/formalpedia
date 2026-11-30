-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.Nj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:35:22.246365+00:00
-- url     : https://prove2.me/submissions/c126b5c5-0bc5-47a9-b6a2-c0103f040e18

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_d7.hex_54.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_N_le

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
theorem _root_.solution (j : ℕ) (hj : j ≤ D.R.m) : (D.R.N j : ℝ) ≤ szPol L := by
  refine le_trans ?_ (N_le L)
  unfold Ranks.N; push_cast
  have : (j : ℝ) ≤ D.R.m := by exact_mod_cast hj
  have : (0:ℝ) ≤ D.R.t + 1 := by positivity
  nlinarith
end Formalism.MainNotions.DIV.Proofs.HHParts

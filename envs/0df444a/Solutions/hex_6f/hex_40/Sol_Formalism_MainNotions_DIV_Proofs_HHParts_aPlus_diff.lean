-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.aPlus_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:49:55.685762+00:00
-- url     : https://prove2.me/submissions/ab45d534-eda9-43d7-be31-58626c39f207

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
theorem _root_.solution (j : ℕ) (ρ : D.what₂.Tau) (i l : ℕ) :
    Formalism.BasicNotions.DV.aPlus D j ρ i - Formalism.BasicNotions.DV.aPlus D j ρ l + (l : ℝ) - (i : ℝ) =
      ((Formalism.BasicNotions.DV.sigPar D ρ i : ℚ) : ℝ) - ((Formalism.BasicNotions.DV.sigPar D ρ l : ℚ) : ℝ) := by
  unfold Formalism.BasicNotions.DV.aPlus Formalism.BasicNotions.DV.aPlusQ
  push_cast
  ring
end Formalism.MainNotions.DIV.Proofs.HHParts

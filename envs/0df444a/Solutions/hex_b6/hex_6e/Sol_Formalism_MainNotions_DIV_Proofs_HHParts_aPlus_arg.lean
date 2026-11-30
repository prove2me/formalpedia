-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.aPlus_arg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:50:58.189163+00:00
-- url     : https://prove2.me/submissions/6233fc07-1b95-417c-946b-85a10ee068cc

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_b3.hex_d1.Thm_Formalism_BasicNotions_DV_nV_cast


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
theorem _root_.solution (j : ℕ) (hj1 : 1 ≤ j) (ρ : D.what₂.Tau) (i : ℕ) :
    Formalism.BasicNotions.DV.aPlus D j ρ i + (((D.R.sigW j).1 : ℕ) : ℝ) - (i : ℝ) =
      ((Formalism.BasicNotions.DV.sigPar D ρ i : ℚ) : ℝ) + ((Formalism.BasicNotions.DV.eQ D j ρ : ℚ) : ℝ) - ((D.R.t : ℝ) - 1) / 2 := by
  have hnv := congrArg (fun q : ℚ => (q : ℝ)) (Formalism.BasicNotions.DV.nV_cast D.R)
  push_cast at hnv
  have hs : (((D.R.sigW j).1 : ℕ) : ℝ) = D.R.k + j - 1 := by
    show ((D.R.k + j - 1 : ℕ) : ℝ) = _
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hs]
  unfold Formalism.BasicNotions.DV.aPlus Formalism.BasicNotions.DV.aPlusQ
  push_cast
  rw [hnv]
  ring
end Formalism.MainNotions.DIV.Proofs.HHParts

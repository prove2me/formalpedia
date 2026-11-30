-- Prove2me | solution 1 for GlobalTheory.LoopC.FrameDet.sum_frameExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:33:32.441584+00:00
-- url     : https://prove2.me/submissions/236fb96d-563b-4685-bf37-8d2901677b5f

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeLatIn
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_28.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantOrderCommonFixedLatticeEmbeddedData
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrameDet
open GlobalTheory.Mass GlobalTheory.Mass.DiscOrder Formalism.HermitianLatticesTheory
namespace GlobalTheory.LoopC.FrameDet
theorem _root_.solution (r : ℕ) : ∑ a : Fin (r + 1), (r - a.val) = frameExp r r ∧ frameExp r (r + 1) = frameExp r r := by
  have h : frameExp r (r + 1) = frameExp r r := by
    rw [frameExp, Finset.sum_Icc_succ_top (by omega), Nat.sub_self, add_zero, frameExp]
  refine ⟨?_, h⟩
  rw [← h, frameExp, Fin.sum_univ_eq_sum_range (fun a => r - a), Finset.range_eq_Ico,
    ← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_Ico_add' (fun a => r + 1 - a) 0 (r + 1) 1]
  exact Finset.sum_congr rfl fun a _ => by omega
end GlobalTheory.LoopC.FrameDet

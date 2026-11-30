-- Prove2me | solution 1 for GlobalTheory.LoopV.Cong.gramM_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:19:37.854381+00:00
-- url     : https://prove2.me/submissions/581f809f-4f5f-4bf3-bc33-a8086af12f1b

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometry
import Theorems.hex_f9.hex_3b.Thm_P2M_GlobalTheory_LoopV_Cong_herm__f7d35b5c2bb6
import Theorems.hex_23.hex_e7.Thm_GlobalTheory_LoopV_Cong_gram_self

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
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cong
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T T' : E}
namespace GlobalTheory.LoopV.Cong
theorem _root_.solution (F : LFlag S r T) (F' : LFlag S r T') (p q) :
    gramM F F' p q = S.hT (Sum.elim (frame F) (frame F') p) (Sum.elim (frame F) (frame F') q) := by
  rcases p with a | a <;> rcases q with b | b
  · exact (gram_self F a b).symm
  · rfl
  · show star (S.hT (frame F b) (frame F' a)) = S.hT (frame F' a) (frame F b)
    exact (herm' _ _).symm
  · exact (gram_self F' a b).symm
end GlobalTheory.LoopV.Cong

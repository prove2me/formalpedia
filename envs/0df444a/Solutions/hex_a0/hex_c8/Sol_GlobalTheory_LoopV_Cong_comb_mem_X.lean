-- Prove2me | solution 1 for GlobalTheory.LoopV.Cong.comb_mem_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:38:15.672275+00:00
-- url     : https://prove2.me/submissions/d7808405-237f-4663-84b9-17be5e064de6

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometry
import Theorems.hex_01.hex_f0.Thm_GlobalTheory_LoopV_Cong_frame_cast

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
theorem _root_.solution (F : LFlag S r T) (c : Fin (r + 1) → E) (hc : c (Fin.last r) = 0) :
    ∑ i, c i • frame F i ∈ Xsp F := by
  rw [Fin.sum_univ_castSucc, hc, zero_smul, add_zero]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  rw [frame_cast]
  show F.fl.e i ∈ Submodule.span E (Set.range F.fl.e)
  exact Submodule.subset_span ⟨i, rfl⟩
end GlobalTheory.LoopV.Cong

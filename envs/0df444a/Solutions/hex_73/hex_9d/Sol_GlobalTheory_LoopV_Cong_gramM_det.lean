-- Prove2me | solution 1 for GlobalTheory.LoopV.Cong.gramM_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:58:01.193159+00:00
-- url     : https://prove2.me/submissions/ac600941-87ed-49fb-a919-ff279c6e3d89

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometry
import Theorems.hex_6d.hex_e7.Thm_GlobalTheory_LoopV_Cong_Dr1_eq
import Theorems.hex_46.hex_8d.Thm_GlobalTheory_SA_IsComp_congr
import Theorems.hex_ba.hex_e1.Thm_GlobalTheory_SA_IsPairMap_congr
import Theorems.hex_bc.hex_49.Thm_GlobalTheory_SA_IsSig_congr
import Theorems.hex_28.hex_6c.Thm_GlobalTheory_SA_TransvG_det_fromBlocks_last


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
theorem _root_.solution (F : LFlag S r T) (F' : LFlag S r T') : (gramM F F').det = (-1) ^ (r + 1) * Gval F F' := by
  have h1 := GlobalTheory.SA.TransvG.det_fromBlocks_last (ZhatL F F') (ZhatL F F')ᴴ T T'
  unfold gramM
  rw [h1]
  congr 1
  have hr : Dl F.fl F'.fl r = ((ZhatL F F').submatrix Fin.castSucc Fin.castSucc).det := by
    show leadMinorE (Zhat F.fl F'.fl) r = _
    unfold leadMinorE
    rw [dif_pos (Nat.le_succ r)]
    rfl
  have hr1 : Dl F.fl F'.fl (r + 1) = (ZhatL F F').det := Dr1_eq F F'
  show _ = Gflag F.fl F'.fl
  unfold Gflag
  rw [hr, hr1, Matrix.det_conjTranspose, ← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose]
end GlobalTheory.LoopV.Cong

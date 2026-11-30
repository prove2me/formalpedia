-- Prove2me | solution 1 for GlobalTheory.SympUnivGroup.cx_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:19:09.564347+00:00
-- url     : https://prove2.me/submissions/6877a5cd-c532-4dd0-807e-5b488646deb7

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction
import Theorems.hex_cd.hex_24.Thm_GlobalTheory_MapOfRealAdd_map_ofReal_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.SympUnivGroup
variable {g : ℕ}
namespace GlobalTheory.SympUnivGroup
theorem _root_.solution {m n : Type} (M N : Matrix m n ℝ) : cx (M + N) = cx M + cx N := by
  first
  | exact @_root_.GlobalTheory.MapOfRealAdd.map_ofReal_add
  | exact _root_.GlobalTheory.MapOfRealAdd.map_ofReal_add
  | (apply _root_.GlobalTheory.MapOfRealAdd.map_ofReal_add <;> assumption)
  | (intros; apply _root_.GlobalTheory.MapOfRealAdd.map_ofReal_add <;> assumption)
  | (intros; apply @_root_.GlobalTheory.MapOfRealAdd.map_ofReal_add <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.MapOfRealAdd.map_ofReal_add ..)
end GlobalTheory.SympUnivGroup

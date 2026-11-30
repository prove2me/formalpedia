-- Prove2me | solution 1 for GlobalTheory.T.mem_forms_iff_exists_equivariant_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:00:21.95682+00:00
-- url     : https://prove2.me/submissions/40e74747-92cf-4daf-9b07-e92234249063

import Mathlib
import Definitions.hex_54.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemFormsIffExistsEquivariantExtension
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_83.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemFormsIffExistsEquivariantExtensionStatement
import Theorems.hex_16.hex_3b.Thm_GlobalTheory_LvT_PtModel_mem_Fi_iff_exists_isExt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (X : Ch D u) (i : ℕ) (M : PtModel X i) (φ : Fn X i), φ ∈ X.fm.Fi i ↔ ∃ Φ, M.IsExt φ Φ := by
  first | exact @GlobalTheory.LvT.PtModel.mem_Fi_iff_exists_isExt | exact GlobalTheory.LvT.PtModel.mem_Fi_iff_exists_isExt | (intros; apply GlobalTheory.LvT.PtModel.mem_Fi_iff_exists_isExt <;> assumption)
end _root_.GlobalTheory.T

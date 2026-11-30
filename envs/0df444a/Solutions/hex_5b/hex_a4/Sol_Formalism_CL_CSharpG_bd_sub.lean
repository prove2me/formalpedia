-- Prove2me | solution 1 for Formalism.CL.CSharpG.bd_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:04:08.399799+00:00
-- url     : https://prove2.me/submissions/5a77f772-3ea6-4e98-b5b8-056317836690

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_9e.hex_ad.Thm_Formalism_CL_CSharpG_bd_add
import Theorems.hex_19.hex_cb.Thm_Formalism_CL_CSharpG_bd_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution {α c : ℝ} {f g : PowerSeries ℚ_[p]} (hf : Bd p α c f) (hg : Bd p α c g) :
    Bd p α c (f - g) := by
  rw [sub_eq_add_neg]; exact bd_add hf (bd_neg hg)
end Formalism.CL.CSharpG

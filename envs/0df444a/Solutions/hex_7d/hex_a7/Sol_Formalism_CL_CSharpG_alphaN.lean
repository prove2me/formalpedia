-- Prove2me | solution 1 for Formalism.CL.CSharpG.alphaN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:56:34.172413+00:00
-- url     : https://prove2.me/submissions/4bfc08cf-785b-4649-8cf4-079a3ef3c6da

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_53.hex_01.Thm_Formalism_CL_CSharpG_p_pos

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
theorem _root_.solution (g : ℕ) : 1 / (p:ℝ) ^ g * ((p ^ (g + 1) : ℕ) : ℝ) = p := by
  have : (0:ℝ) < (p:ℝ) ^ g := pow_pos p_pos g
  push_cast; rw [pow_succ]; field_simp
end Formalism.CL.CSharpG

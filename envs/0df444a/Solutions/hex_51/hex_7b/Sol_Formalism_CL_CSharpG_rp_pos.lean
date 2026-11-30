-- Prove2me | solution 1 for Formalism.CL.CSharpG.rp_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:54:40.345191+00:00
-- url     : https://prove2.me/submissions/3ef4409f-9a0d-400a-a5de-d5350434e42d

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
theorem _root_.solution (x : ℝ) : (0 : ℝ) < (p : ℝ) ^ x := Real.rpow_pos_of_pos p_pos x
end Formalism.CL.CSharpG

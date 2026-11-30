-- Prove2me | solution 1 for Formalism.CL.CSharpG.TT_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:49:26.138318+00:00
-- url     : https://prove2.me/submissions/52fa4aee-ed96-41d1-8669-6c9dfe394fad

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_37.hex_c7.Thm_Formalism_CL_CSharpG_TT_coeff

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
theorem _root_.solution (g : ℕ) : Dg p (p ^ (g + 1)) (TT p g) := by
  intro b hb; rw [TT_coeff, if_neg (by omega)]
end Formalism.CL.CSharpG

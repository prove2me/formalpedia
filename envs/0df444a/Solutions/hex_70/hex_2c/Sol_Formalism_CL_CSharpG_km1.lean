-- Prove2me | solution 1 for Formalism.CL.CSharpG.km1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:39:28.039828+00:00
-- url     : https://prove2.me/submissions/9a363c24-afab-40ca-8de4-a66f567cd670

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG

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
theorem _root_.solution : (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by
  rw [Nat.cast_sub hp.out.one_le, Nat.cast_one]
end Formalism.CL.CSharpG

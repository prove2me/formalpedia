-- Prove2me | solution 1 for Formalism.CL.CSharpG.dg_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:18:56.827613+00:00
-- url     : https://prove2.me/submissions/9714810d-7b03-4d7d-b22f-a6a6cd016262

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
theorem _root_.solution {D : ℕ} {f g : PowerSeries ℚ_[p]} (hf : Dg p D f) (hg : Dg p D g) :
    Dg p D (f + g) := by
  intro b hb; rw [map_add, hf b hb, hg b hb, add_zero]
end Formalism.CL.CSharpG

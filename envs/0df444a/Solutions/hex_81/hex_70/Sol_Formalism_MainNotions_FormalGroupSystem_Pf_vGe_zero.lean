-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vGe_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:31:43.964025+00:00
-- url     : https://prove2.me/submissions/aa2e4b18-b904-4260-b9c8-1ebb7781ac92

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_a0.hex_07.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGe_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (j : ℕ) (g : ℝ) : X.vGe j 0 g := by
  exact (vGe_iff X).2 ⟨0, (X.Int j).zero_mem, smul_zero _⟩
end Formalism.MainNotions.FormalGroupSystem.Pf

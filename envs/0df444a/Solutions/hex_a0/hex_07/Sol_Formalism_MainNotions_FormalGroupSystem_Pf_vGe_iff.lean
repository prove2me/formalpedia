-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vGe_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:00:55.64196+00:00
-- url     : https://prove2.me/submissions/f08cd6bb-4cf3-4741-aec3-c9ba61116b1d

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_90.hex_fd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_scale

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
theorem _root_.solution {j : ℕ} {F : X.Fm j} {g : ℝ} : X.vGe j F g ↔ ∃ F0 ∈ X.Int j, X.vsc g • F0 = F := by
  unfold Sys.vGe
  exact mem_scale
end Formalism.MainNotions.FormalGroupSystem.Pf

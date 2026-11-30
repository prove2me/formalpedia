-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:33:46.968499+00:00
-- url     : https://prove2.me/submissions/7fee138d-a931-490d-b425-276e07f3539b

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_1e.hex_c2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_intK
import Theorems.hex_3c.hex_d4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_zero_iff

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
theorem _root_.solution : X.vGeK 1 0 := by
  exact (vGeK_zero_iff X).2 ((mem_intK X).2 ⟨1, map_one _⟩)
end Formalism.MainNotions.FormalGroupSystem.Pf

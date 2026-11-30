-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:01:44.796205+00:00
-- url     : https://prove2.me/submissions/8027952c-ce68-4b18-8c86-754233645cd0

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_90.hex_fd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_scale
import Theorems.hex_1e.hex_c2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_intK
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution {x : X.G.Kf} {g : ℝ} :
    X.vGeK x g ↔ ∃ a : X.G.O, X.vsc g * algebraMap X.G.O X.G.Kf a = x := by
  unfold Sys.vGeK
  rw [mem_scale]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := (mem_intK X).1 hy
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, (mem_intK X).2 ⟨a, rfl⟩, rfl⟩
end Formalism.MainNotions.FormalGroupSystem.Pf

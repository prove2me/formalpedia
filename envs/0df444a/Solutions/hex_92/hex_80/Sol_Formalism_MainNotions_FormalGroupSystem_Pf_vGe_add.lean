-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vGe_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:33:50.139052+00:00
-- url     : https://prove2.me/submissions/70939cef-96d6-4cd8-acf2-b4886b7f92d1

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
theorem _root_.solution {j : ℕ} {F F' : X.Fm j} {g : ℝ} (h : X.vGe j F g) (h' : X.vGe j F' g) : X.vGe j (F + F') g := by
  obtain ⟨F0, h0, rfl⟩ := (vGe_iff X).1 h
  obtain ⟨F1, h1, rfl⟩ := (vGe_iff X).1 h'
  exact (vGe_iff X).2 ⟨F0 + F1, add_mem h0 h1, smul_add _ _ _⟩
end Formalism.MainNotions.FormalGroupSystem.Pf

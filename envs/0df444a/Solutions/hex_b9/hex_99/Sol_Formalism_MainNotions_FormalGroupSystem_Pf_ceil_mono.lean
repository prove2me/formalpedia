-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ceil_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:26.869134+00:00
-- url     : https://prove2.me/submissions/742da502-0e0f-45c0-86ed-4c51d729360e

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm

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
theorem _root_.solution {g g' : ℝ} (h : g' ≤ g) : ⌈g' * (X.eO : ℝ)⌉ ≤ ⌈g * (X.eO : ℝ)⌉ := by
  exact Int.ceil_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
end Formalism.MainNotions.FormalGroupSystem.Pf

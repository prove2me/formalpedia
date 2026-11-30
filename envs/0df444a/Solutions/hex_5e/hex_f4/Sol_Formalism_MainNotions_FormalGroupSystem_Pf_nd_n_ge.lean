-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nd_n_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:49:29.500206+00:00
-- url     : https://prove2.me/submissions/8fbd02e8-1440-44be-9d69-7d1134bac22b

import Definitions.hex_68.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdLszLe
import Definitions.hex_1e.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdBNonneg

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
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution : (1 : ℝ) ≤ (D.R.n : ℝ) := by
  have h1 := D.R.two_le_m
  have h2 := D.R.m_le_f
  have h3 : 1 ≤ D.R.n := by unfold Ranks.n; omega
  exact_mod_cast h3
end Formalism.MainNotions.FormalGroupSystem.Pf

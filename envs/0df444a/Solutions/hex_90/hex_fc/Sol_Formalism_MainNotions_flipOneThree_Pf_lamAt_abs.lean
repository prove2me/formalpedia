-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.lamAt_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:12:06.730239+00:00
-- url     : https://prove2.me/submissions/34dad50f-50c0-4471-be54-395a2e794af5

import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {n' m : ℕ} (lamO : Fin n' → Fin (m + 1) → ℤ) (c : ℕ) (h : ∀ s i, |lamO s i| ≤ c) (s : Fin n')
    (i : Fin (m + 1)) : |lamAt lamO s i| ≤ c := by
  unfold lamAt
  split_ifs
  · exact h s i
  · rw [abs_neg]; exact h s _
end Formalism.MainNotions.flipOneThree.Pf

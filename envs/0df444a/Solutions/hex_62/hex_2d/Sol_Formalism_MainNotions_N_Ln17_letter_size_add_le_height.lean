-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.letter_size_add_le_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:33:34.727641+00:00
-- url     : https://prove2.me/submissions/93f936a3-dba2-4bab-be22-60bf7e56c719

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
import Definitions.hex_83.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SumPadicValIntWindowLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution {n : ℕ} (b w S η : ℕ) (size : ZMod n → ℕ) (h20w : 20 * w ≤ b)
    (hnt : ∀ i, ¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size i → size i ≤ w) (x : ZMod n) :
    size x + S ≤ Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size := by
  unfold Formalism.MainNotions.TruncatedSeriesCountingBounds.hB
  split_ifs with hT
  · by_cases hx : Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size x
    · unfold Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick at hx
      omega
    · have := hnt x hx
      omega
  · have hx : ¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size x := fun hh => hT ⟨x, hh⟩
    have := hnt x hx
    omega
end Formalism.MainNotions.N.Ln17

-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.antitone_of_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:11:44.19693+00:00
-- url     : https://prove2.me/submissions/be12ee1d-093e-4be5-9c25-cd523ef0fe45

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {r K : ℕ} (n1 : Fin r → ℤ) (k1 : Fin K → ℤ) (h : Antitone (Fin.append n1 k1)) :
    Antitone n1 ∧ Antitone k1 := by
  constructor
  · intro a b hab
    have := h (show Fin.castAdd K a ≤ Fin.castAdd K b from hab)
    rwa [Fin.append_left, Fin.append_left] at this
  · intro a b hab
    have hab' : r + a.val ≤ r + b.val := by
      have : a.val ≤ b.val := hab
      omega
    have := h (show Fin.natAdd r a ≤ Fin.natAdd r b from hab')
    rwa [Fin.append_right, Fin.append_right] at this
end Formalism.MainNotions.LemmaBAlt

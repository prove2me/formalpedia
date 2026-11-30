-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.column_height_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:06:44.776049+00:00
-- url     : https://prove2.me/submissions/77024a2b-e0e7-4b43-8225-a534419aa654

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero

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
theorem _root_.solution {n : ℕ} {mu : Fin n → ℤ} (hmu : Dominant mu) (c : ℤ) (m : Fin n) :
    m.val < colH mu c ↔ c ≤ mu m := by
  constructor
  · intro h
    by_contra hc
    have hsub : (univ.filter fun x => c ≤ mu x) ⊆ Finset.Iio m := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_Iio]
      by_contra hxm
      exact hc (hx.2.trans (hmu (not_lt.1 hxm)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    unfold colH at h
    omega
  · intro h
    have hsub : Finset.Iic m ⊆ (univ.filter fun x => c ≤ mu x) := by
      intro x hx
      rw [Finset.mem_Iic] at hx
      rw [Finset.mem_filter]
      exact ⟨mem_univ _, h.trans (hmu hx)⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    unfold colH
    omega
end Formalism.MainNotions.LemmaBAlt

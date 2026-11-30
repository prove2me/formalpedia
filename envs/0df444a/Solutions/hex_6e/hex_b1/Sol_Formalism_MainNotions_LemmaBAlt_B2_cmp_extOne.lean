-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.cmp_extOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:16:11.357134+00:00
-- url     : https://prove2.me/submissions/bd2d5549-b4d5-44d9-9d62-a9745a3c46eb

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Theorems.hex_08.hex_25.Thm_Formalism_MainNotions_LemmaBAlt_B2_cmp_one
import Theorems.hex_0c.hex_e4.Thm_Formalism_MainNotions_LemmaBAlt_B2_eq_empty_iff_split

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
open Formalism.MainNotions.LemmaBAlt.B2
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt.B2
theorem _root_.solution (J : Finset (Fin (r + K))) :
    weightedHomogeneousComponent wv 0 (extOne J : MvPolynomial σ R) = extOne (Jp J) * extOne (Jt J) := by
  unfold extOne
  by_cases h : J = ∅
  · have h' := (eq_empty_iff_split J).mp h
    rw [if_pos h, if_pos h'.1, if_pos h'.2, cmp_one, mul_one]
  · rw [if_neg h, map_zero]
    by_cases h1 : Jp J = ∅
    · have h2 : Jt J ≠ ∅ := fun h2 => h ((eq_empty_iff_split J).mpr ⟨h1, h2⟩)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
end Formalism.MainNotions.LemmaBAlt.B2

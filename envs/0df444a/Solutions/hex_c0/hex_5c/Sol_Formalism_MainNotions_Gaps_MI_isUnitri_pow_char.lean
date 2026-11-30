-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.MI.isUnitri_pow_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:41:41.838274+00:00
-- url     : https://prove2.me/submissions/24c0a29e-3d38-475b-ad33-a4cef7afd08f

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
import Theorems.hex_86.hex_c8.Thm_Formalism_MainNotions_Gaps_MI_strictUp_pow_eq_zero
import Theorems.hex_d3.hex_fb.Thm_Formalism_MainNotions_Gaps_MI_strictUp_sub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
variable {F : Type} [CommRing F] {k : ℕ}
namespace Formalism.MainNotions.Gaps.MI
theorem _root_.solution (g : ℕ) [Fact g.Prime] [CharP F g] [Nontrivial F]
    {A : Matrix (Fin k) (Fin k) F} (hA : IsUnitri A) : A ^ (g ^ k) = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Subsingleton.elim _ _
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have h1 : (A - 1) ^ (g ^ k) = A ^ (g ^ k) - 1 ^ (g ^ k) :=
      sub_pow_char_pow_of_commute (h := Commute.one_right A) ..
    have h2 : (A - 1) ^ (g ^ k) = 0 :=
      strictUp_pow_eq_zero (strictUp_sub_one hA)
        (le_of_lt (Nat.lt_pow_self (Fact.out : g.Prime).one_lt))
    rw [h2, one_pow] at h1
    exact (sub_eq_zero.mp h1.symm)
end Formalism.MainNotions.Gaps.MI

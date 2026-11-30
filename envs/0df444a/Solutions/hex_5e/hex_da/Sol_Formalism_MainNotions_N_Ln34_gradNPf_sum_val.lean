-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.gradNPf_sum_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:02:51.608967+00:00
-- url     : https://prove2.me/submissions/ee026f8c-89f5-45e9-a560-a8dc13c97b4d

import Mathlib
import Definitions.hex_8d.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Finset
variable {L O : Type*} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L)
  (hι : Function.Injective ι) (hR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (l : ℕ) [hp : Fact l.Prime] (N : ℕ) :
    ∑ y ∈ Ico 1 (N + 1), (1 + padicValNat l y) = N + padicValNat l N.factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ N + 1), ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero N) (Nat.factorial_ne_zero N)]
    ring
end Formalism.MainNotions.N.Ln34

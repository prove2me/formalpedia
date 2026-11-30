-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_padicValNat_factorial_le_div_sub_one__e77ecab7301d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:54.122848+00:00
-- url     : https://prove2.me/submissions/4ac10a1a-916d-45dc-97c4-ff213549cae9

import Mathlib
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Finset
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l : ℕ) [hp : Fact l.Prime] (n : ℕ) :
    (padicValNat l n.factorial : ℝ) ≤ n / ((l : ℝ) - 1) := by
  have hl : 2 ≤ l := hp.out.two_le
  have hlR : (0 : ℝ) < (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have key := sub_one_mul_padicValNat_factorial (p := l) n
  have hle : (l - 1) * padicValNat l n.factorial ≤ n := by
    rw [key]; exact Nat.sub_le _ _
  have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h' : ((l : ℝ) - 1) * (padicValNat l n.factorial : ℝ) ≤ n := by
    rw [← hcast]; exact_mod_cast hle
  rw [le_div_iff₀ hlR]
  linarith [mul_comm ((l : ℝ) - 1) (padicValNat l n.factorial : ℝ)]
end Formalism.MainNotions.N.FrobeniusPowerSeries

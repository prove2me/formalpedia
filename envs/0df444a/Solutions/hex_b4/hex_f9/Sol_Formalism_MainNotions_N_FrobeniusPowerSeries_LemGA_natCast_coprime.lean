-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.natCast_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:54.860957+00:00
-- url     : https://prove2.me/submissions/81242dcb-df9b-404a-8fc3-3507dffe7126

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub
import Theorems.hex_33.hex_f8.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_zero_lt_one__0d6f370731b5
import Theorems.hex_52.hex_ff.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_natCast_nonneg
import Theorems.hex_bc.hex_b1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_intCast_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
variable {LL : Type*} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
theorem _root_.solution (l : ℕ) (hvl : v (l : LL) = 1) (n : ℕ) (hn : Nat.Coprime n l) :
    v (n : LL) = 0 := by
  have hb : ((Nat.gcd n l : ℕ) : ℤ) = n * Nat.gcdA n l + l * Nat.gcdB n l := Nat.gcd_eq_gcd_ab n l
  rw [show Nat.gcd n l = 1 from hn] at hb
  have h1 : (1 : LL) = (n : LL) * (Nat.gcdA n l : LL) + (l : LL) * (Nat.gcdB n l : LL) := by
    have := congrArg (fun z : ℤ => (z : LL)) hb
    push_cast at this
    exact this
  rcases (natCast_nonneg v n).lt_or_eq with hlt | heq
  · exfalso
    have h2 : 0 < v ((n : LL) * (Nat.gcdA n l : LL) + (l : LL) * (Nat.gcdB n l : LL)) := by
      apply AddValuation.map_lt_add
      · rw [AddValuation.map_mul]
        exact lt_of_lt_of_le hlt (le_add_of_nonneg_right (intCast_nonneg v _))
      · rw [AddValuation.map_mul, hvl]
        exact lt_of_lt_of_le zero_lt_one' (le_add_of_nonneg_right (intCast_nonneg v _))
    rw [← h1, AddValuation.map_one] at h2
    exact lt_irrefl _ h2
  · exact heq.symm
end Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA

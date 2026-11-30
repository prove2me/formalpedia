-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.chi_pow_nat_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:41:40.669066+00:00
-- url     : https://prove2.me/submissions/daab07e3-0a4f-49e5-8c82-863b1563da9a

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub
import Theorems.hex_33.hex_f8.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_zero_lt_one__0d6f370731b5
import Theorems.hex_25.hex_2c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_pow_coprime_val
import Theorems.hex_f6.hex_a8.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_pow_lk_val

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
theorem _root_.solution (l : ℕ) (hl : l.Prime) (hl2 : l ≠ 2) (hvl : v (l : LL) = 1) (χ : LL)
    (hχ : v (χ - 1) = 1) (n : ℕ) (hn : n ≠ 0) :
    v (χ ^ n - 1) = ((1 + padicValNat l n : ℕ) : WithTop ℚ) := by
  obtain ⟨k, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn l hl.ne_one
  have hr0 : r ≠ 0 := by rintro rfl; simp at hn
  have hcop : Nat.Coprime r l := ((Nat.Prime.coprime_iff_not_dvd hl).mpr hr).symm
  have : Fact l.Prime := ⟨hl⟩
  have hpv : padicValNat l (l ^ k * r) = k := by
    rw [padicValNat.mul (pow_ne_zero k hl.ne_zero) hr0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hr, add_zero]
  have hk0 : (0 : WithTop ℚ) ≤ k := by exact_mod_cast (Nat.cast_nonneg k : (0 : ℚ) ≤ k)
  have hlk := pow_lk_val v l hl hl2 hvl (le_refl 1) hχ k
  rw [hpv, pow_mul, pow_coprime_val v l hvl
    (lt_of_lt_of_le zero_lt_one' (le_add_of_nonneg_right hk0)) hlk r hcop]
  push_cast
  rfl
end Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA

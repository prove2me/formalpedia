-- Prove2me | solution 1 for DualFramesAlt.Val.emult_zpow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:26:56.382097+00:00
-- url     : https://prove2.me/submissions/dff25e92-5736-4721-8fec-d59a90866f03

import Mathlib
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
import Theorems.hex_9b.hex_c8.Thm_DualFramesAlt_Val_emult_pow_sub_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace DualFramesAlt.Val
open scoped BigOperators
section SlopeTestRemainingChoices
variable {p : ℕ} [hp : Fact p.Prime]
private theorem prime_prime_padicInt : Prime (p : ℤ_[p]) := PadicInt.irreducible_p.prime
private theorem not_prime_dvd_padicInt_unit (w : ℤ_[p]ˣ) : ¬ (p : ℤ_[p]) ∣ (w : ℤ_[p]) :=
  fun h => prime_prime_padicInt.not_unit (isUnit_of_dvd_unit h (Units.isUnit _))
end SlopeTestRemainingChoices
end DualFramesAlt.Val
end

set_option autoImplicit false
open DualFramesAlt DualFramesAlt.Val
open scoped BigOperators
variable {p : ℕ} [hp : Fact p.Prime]
namespace DualFramesAlt.Val
theorem _root_.solution (hodd : p ≠ 2) (u : ℤ_[p]ˣ) (hdvd : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1)
    (he : emultiplicity (p : ℤ_[p]) ((u : ℤ_[p]) - 1) = 1) {i : ℤ} (hi : i ≠ 0) :
    emultiplicity (p : ℤ_[p]) (((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1)
      = ((1 + padicValNat p i.natAbs : ℕ) : ℕ∞) := by
  have hP : Prime (p : ℤ_[p]) := prime_prime_padicInt
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · have hn : n ≠ 0 := by
      rintro rfl
      exact hi (by simp)
    have hab : ((n : ℤ)).natAbs = n := by simp
    rw [hab, zpow_natCast, Units.val_pow_eq_pow_val]
    exact emult_pow_sub_one hodd hdvd he hn
  · have hn : n ≠ 0 := by
      rintro rfl
      exact hi (by simp)
    have hab : (-(n : ℤ)).natAbs = n := by simp
    have h1 : (((u ^ n)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p]) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, Units.inv_mul]
    have hrw : (((u ^ (-(n : ℤ))) : ℤ_[p]ˣ) : ℤ_[p]) - 1
        = (((u ^ n)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * -((u : ℤ_[p]) ^ n - 1) := by
      rw [zpow_neg, zpow_natCast]
      linear_combination h1
    rw [hab, hrw, emultiplicity_mul hP, emultiplicity_eq_zero.mpr (not_prime_dvd_padicInt_unit _), zero_add,
      emultiplicity_neg]
    exact emult_pow_sub_one hodd hdvd he hn
end DualFramesAlt.Val

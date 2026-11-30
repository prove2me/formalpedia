-- Prove2me | solution 1 for DualFramesAlt.Val.emult_pow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:18:17.255916+00:00
-- url     : https://prove2.me/submissions/45aa9462-b927-4cc6-9621-3d0579128b35

import Mathlib
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
import Theorems.hex_e7.hex_45.Thm_DualFramesAlt_Val_not_dvd_of_dvd_sub_one
import Theorems.hex_2c.hex_c8.Thm_DualFramesAlt_Val_dvd_of_natCast_dvd_natCast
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
end SlopeTestRemainingChoices
end DualFramesAlt.Val
end

set_option autoImplicit false
open DualFramesAlt DualFramesAlt.Val
open scoped BigOperators
variable {p : ℕ} [hp : Fact p.Prime]
namespace DualFramesAlt.Val
theorem _root_.solution (hodd : p ≠ 2) {u : ℤ_[p]} (hdvd : (p : ℤ_[p]) ∣ u - 1)
    (he : emultiplicity (p : ℤ_[p]) (u - 1) = 1) {k : ℕ} (hk : k ≠ 0) :
    emultiplicity (p : ℤ_[p]) (u ^ k - 1) = ((1 + padicValNat p k : ℕ) : ℕ∞) := by
  have hP : Prime (p : ℤ_[p]) := prime_prime_padicInt
  have hp1 : Odd p := hp.out.odd_of_ne_two hodd
  have hu : ¬ (p : ℤ_[p]) ∣ u := not_dvd_of_dvd_sub_one hdvd
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk p hp.out.ne_one
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero p)
  have hval : padicValNat p (p ^ e * m) = e := by
    rw [padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm, add_zero]
  have h1 : emultiplicity (p : ℤ_[p]) (u ^ p ^ e - 1 ^ p ^ e) = 1 + e := by
    rw [emultiplicity_pow_prime_pow_sub_pow_prime_pow hP hp1 hdvd hu e, he]
  rw [one_pow] at h1
  have hx : ¬ (p : ℤ_[p]) ∣ u ^ p ^ e := fun h => hu (hP.dvd_of_dvd_pow h)
  have hxy : (p : ℤ_[p]) ∣ u ^ p ^ e - 1 := by
    have h2 := sub_dvd_pow_sub_pow u 1 (p ^ e)
    rw [one_pow] at h2
    exact hdvd.trans h2
  have hmR : ¬ (p : ℤ_[p]) ∣ (m : ℤ_[p]) := fun h => hm (dvd_of_natCast_dvd_natCast h)
  have key : emultiplicity (p : ℤ_[p]) ((u ^ p ^ e) ^ m - 1 ^ m)
      = emultiplicity (p : ℤ_[p]) (u ^ p ^ e - 1) :=
    emultiplicity_pow_sub_pow_of_prime hP hxy hx hmR
  rw [one_pow, ← pow_mul] at key
  rw [key, h1, hval]
  norm_cast
end DualFramesAlt.Val

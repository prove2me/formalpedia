-- Prove2me | solution 1 for KStar.TotallyRealRoots.eq_one_of_mem_princ_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:45:45.925906+00:00
-- url     : https://prove2.me/submissions/012fa6df-550c-4b59-bdbf-a5f1d90f1e53

import Definitions.hex_49.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_UnitsMapSurjOfZmod
import Definitions.hex_cb.hex_5e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_EqOneOfMemPrincOne
import Theorems.hex_6b.hex_83.Thm_KStar_TotallyRealRoots_mem_princ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
private theorem toZMod_eq_zero_iff (x : ℤ_[l]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
private theorem eq_one_of_toZMod {o : ℕ} (ho : ¬ l ∣ o) {ζ : ℤ_[l]ˣ}
    (hζ : ζ ∈ rootsOfUnity o ℤ_[l]) (h1 : PadicInt.toZMod (ζ : ℤ_[l]) = 1) : ζ = 1 := by
  rw [mem_rootsOfUnity'] at hζ
  have h := mul_geom_sum (ζ : ℤ_[l]) o
  rw [hζ, sub_self, mul_eq_zero] at h
  rcases h with h | h
  · exact Units.ext (by simpa [sub_eq_zero] using h)
  · exfalso
    have := congrArg PadicInt.toZMod h
    rw [map_sum, map_zero] at this
    simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at this
    exact ho ((ZMod.natCast_eq_zero_iff o l).1 this)
end KStar.TotallyRealRoots
end

set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
namespace KStar.TotallyRealRoots
theorem _root_.solution {o : ℕ} (ho : ¬ l ∣ o) {ζ : ℤ_[l]ˣ}
    (hζ : ζ ∈ rootsOfUnity o ℤ_[l]) (h1 : ζ ∈ princ l 1) : ζ = 1 := by
  refine eq_one_of_toZMod ho hζ ?_
  rw [mem_princ, pow_one, ← PadicInt.norm_lt_one_iff_dvd, ← toZMod_eq_zero_iff, map_sub, map_one,
    sub_eq_zero] at h1
  exact h1
end KStar.TotallyRealRoots

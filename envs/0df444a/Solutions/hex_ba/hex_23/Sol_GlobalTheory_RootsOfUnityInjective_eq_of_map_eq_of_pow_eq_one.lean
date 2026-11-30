-- Prove2me | solution 1 for GlobalTheory.RootsOfUnityInjective.eq_of_map_eq_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T20:07:09.175361+00:00
-- url     : https://prove2.me/submissions/c1016324-1af0-4e47-9b09-5050eade42f1

import Mathlib
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EqOfMapEqOfPowEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RootsOfUnityInjective
namespace GlobalTheory.RootsOfUnityInjective
theorem _root_.solution {R k : Type} [CommRing R] [IsDomain R] [CommRing k] [IsDomain k]
    (π : R →+* k) {N : ℕ} (hN : (N : k) ≠ 0) {u w : R} (hu : u ^ N = 1) (hw : w ^ N = 1)
    (h : π u = π w) : u = w := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hN Nat.cast_zero
  have hgeom := geom_sum₂_mul u w N
  rw [hu, hw, sub_self] at hgeom
  rcases mul_eq_zero.mp hgeom with h0 | h0
  · exfalso
    have h1 := congrArg π h0
    rw [map_sum, map_zero] at h1
    simp only [map_mul, map_pow, h] at h1
    have hpow : (π w) ^ N = 1 := by rw [← map_pow, hw, map_one]
    have hterm : ∀ i ∈ Finset.range N, π w ^ i * π w ^ (N - 1 - i) = π w ^ (N - 1) := by
      intro i hi
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.mp hi
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hN h2
    · have hw0 : π w ≠ 0 := by
        intro hz
        rw [hz, zero_pow hN0] at hpow
        exact zero_ne_one hpow
      exact pow_ne_zero _ hw0 h2
  · exact sub_eq_zero.mp h0
end GlobalTheory.RootsOfUnityInjective

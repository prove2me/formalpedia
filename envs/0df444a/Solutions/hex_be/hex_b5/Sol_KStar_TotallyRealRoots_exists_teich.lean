-- Prove2me | solution 1 for KStar.TotallyRealRoots.exists_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:51.194262+00:00
-- url     : https://prove2.me/submissions/561746dc-fcdf-4f8a-9e98-f3cfa55c038b

import Definitions.hex_49.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_UnitsMapSurjOfZmod
import Definitions.hex_cb.hex_5e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_EqOneOfMemPrincOne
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
private theorem val_red (u : ℤ_[l]ˣ) :
    ((red l u : (ZMod l)ˣ) : ZMod l) = PadicInt.toZMod (u : ℤ_[l]) := rfl
private theorem exists_root_lift (a : ℤ_[l]) (ha : PadicInt.toZMod a ≠ 0) :
    ∃ ζ ∈ rootsOfUnity (l - 1) ℤ_[l], PadicInt.toZMod (ζ : ℤ_[l]) = PadicInt.toZMod a := by
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hna : ‖a‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one a) (not_lt.1 fun h => ha ?_)
    exact (toZMod_eq_zero_iff a).2 h
  set F : Polynomial ℤ := Polynomial.X ^ (l - 1) - 1 with hF
  have hev : ∀ z : ℤ_[l], Polynomial.aeval z F = z ^ (l - 1) - 1 := by
    intro z; simp [hF]
  have hder : ‖Polynomial.aeval a (Polynomial.derivative F)‖ = 1 := by
    have : Polynomial.aeval a (Polynomial.derivative F)
        = ((l - 1 : ℕ) : ℤ_[l]) * a ^ (l - 1 - 1) := by
      rw [hF, Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
        Polynomial.derivative_X_pow, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        map_natCast]
    rw [this, norm_mul, norm_pow, hna, PadicInt.norm_natCast_p_sub_one]
    simp
  have hnorm : ‖Polynomial.aeval a F‖ < ‖Polynomial.aeval a (Polynomial.derivative F)‖ ^ 2 := by
    rw [hder, one_pow, hev, ← toZMod_eq_zero_iff, map_sub, map_pow, map_one,
      ZMod.pow_card_sub_one_eq_one ha, sub_self]
  obtain ⟨z, hz, hza, -⟩ := hensels_lemma hnorm
  rw [hev, sub_eq_zero] at hz
  rw [hder, ← toZMod_eq_zero_iff, map_sub, sub_eq_zero] at hza
  have hu : IsUnit z := IsUnit.of_pow_eq_one hz (by omega)
  refine ⟨hu.unit, ?_, by simpa using hza⟩
  rw [mem_rootsOfUnity']
  simpa using hz
end KStar.TotallyRealRoots
end

set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
namespace KStar.TotallyRealRoots
theorem _root_.solution (u : ℤ_[l]ˣ) :
    ∃ ζ ∈ rootsOfUnity (l - 1) ℤ_[l], red l ζ = red l u := by
  obtain ⟨ζ, h1, h2⟩ := exists_root_lift (u : ℤ_[l]) (by rw [← val_red]; exact Units.ne_zero _)
  exact ⟨ζ, h1, Units.ext (by rw [val_red, val_red, h2])⟩
end KStar.TotallyRealRoots

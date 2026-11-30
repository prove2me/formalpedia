-- Prove2me | solution 1 for GlobalTheory.MomOne.OKArith.exists_root_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:47:22.864331+00:00
-- url     : https://prove2.me/submissions/c16c82c5-a603-4c1f-8032-6de0c58ac0a7

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.OKArith
variable {q : ℕ} [hq : Fact q.Prime]
namespace GlobalTheory.MomOne.OKArith
theorem _root_.solution {d k : ℕ} (hk : 4 * k = d + 1) (hs : Split d q) :
    ∃ a : ℤ, (q : ℤ) ∣ a ^ 2 - a + k := by
  rcases hs with ⟨rfl, h⟩ | ⟨h2, h⟩
  · exact ⟨0, by simp; omega⟩
  · rw [← jacobiSym.legendreSym.to_jacobiSym] at h
    have h0 : (((-(d : ℤ) : ℤ)) : ZMod q) ≠ 0 := by
      intro h0
      rw [(legendreSym.eq_zero_iff q _).2 h0] at h; omega
    obtain ⟨b, hb⟩ := (legendreSym.eq_one_iff q h0).1 h
    have h2' : (2 : ZMod q) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      exact h2 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).1 this)
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective ((b + 1) / 2)
    refine ⟨a, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hb ⊢
    have hk' : (4 : ZMod q) * k = d + 1 := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod q) hk
    have ha' : 2 * (a : ZMod q) = b + 1 := by rw [ha]; field_simp
    have : (2 : ZMod q) ^ 2 * ((a : ZMod q) ^ 2 - a + k) = 0 := by
      linear_combination (2 * a + b - 1) * ha' + hk' - hb
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ h2')
end GlobalTheory.MomOne.OKArith

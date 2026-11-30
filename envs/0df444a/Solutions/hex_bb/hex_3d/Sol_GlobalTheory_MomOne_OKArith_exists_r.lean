-- Prove2me | solution 1 for GlobalTheory.MomOne.OKArith.exists_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:22:30.594385+00:00
-- url     : https://prove2.me/submissions/9f72a37b-4c08-45ba-b924-48089e5ade84

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Theorems.hex_2f.hex_e9.Thm_GlobalTheory_MomOne_OKArith_w_sq
import Theorems.hex_32.hex_97.Thm_GlobalTheory_MomOne_OKArith_norm_d
import Theorems.hex_68.hex_f6.Thm_GlobalTheory_MomOne_OKArith_exists_root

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
theorem _root_.solution {d k : ℕ} (hk : 4 * k = d + 1) (hs : Split d q) (ι : ℂ ≃+* ℂ_[q]) :
    ∃ r : ℤ_[q], ι (wK d) = zcHom q r ∧ IsUnit (2 * r - 1) := by
  obtain ⟨z, hz⟩ := exists_root hk hs
  have hk' : (4 : ℤ_[q]) * k = d + 1 := by exact_mod_cast congrArg (Nat.cast : ℕ → ℤ_[q]) hk
  have hu : IsUnit (2 * z - 1) := by
    have : (2 * z - 1) ^ 2 = -(d : ℤ_[q]) := by linear_combination 4 * hz - hk'
    have h2 : IsUnit ((2 * z - 1) ^ 2) := by
      rw [this, PadicInt.isUnit_iff, norm_neg, norm_d hs]
    exact (isUnit_pow_iff two_ne_zero).1 h2
  have h1 := congrArg ι (w_sq hk)
  have h2 := congrArg (zcHom q) hz
  simp only [map_pow, map_sub, map_add, map_natCast, map_zero] at h1 h2
  have : (ι (wK d) - zcHom q z) * (ι (wK d) - (1 - zcHom q z)) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.1 this with h | h
  · exact ⟨z, sub_eq_zero.1 h, hu⟩
  · refine ⟨1 - z, by rw [sub_eq_zero.1 h]; simp, ?_⟩
    have : 2 * (1 - z) - 1 = -(2 * z - 1) := by ring
    rw [this]; exact hu.neg
end GlobalTheory.MomOne.OKArith

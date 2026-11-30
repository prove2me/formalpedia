-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.coeff_sS_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:46:30.823802+00:00
-- url     : https://prove2.me/submissions/43938b2c-a7cc-4a76-a110-32c2061b2cad

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS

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
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Shift
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.Shift
theorem _root_.solution (ζ : ℂ_[q]) (m n : ℕ) :
    coeff n (sS ζ ^ m) = (m.choose n : ℂ_[q]) * ζ ^ n * (ζ - 1) ^ (m - n) := by
  have hs : sS ζ = C ζ * X + C (ζ - 1) := by
    simp only [sS, map_sub, map_one]
    ring
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (C ζ * X) ^ k * C (ζ - 1) ^ (m - k) * (m.choose k : ℂ_[q]⟦X⟧) =
        C (ζ ^ k * (ζ - 1) ^ (m - k) * (m.choose k : ℂ_[q])) * X ^ k := by
    intro k _
    simp only [mul_pow, map_mul, map_pow, map_natCast]
    ring
  rw [hs, add_pow, Finset.sum_congr rfl hterm, map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · ring
  · rw [Finset.mem_range] at hn
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
end GlobalTheory.MomOne.Shift

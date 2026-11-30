-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.DT_shiftS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:21:33.465672+00:00
-- url     : https://prove2.me/submissions/0fa90308-ab66-46dd-b0c4-df028d5a69d2

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Theorems.hex_18.hex_af.Thm_GlobalTheory_MomOne_Shift_coeff_shiftS
import Theorems.hex_a4.hex_f5.Thm_GlobalTheory_MomOne_Shift_summable_term
import Theorems.hex_73.hex_ba.Thm_GlobalTheory_MomOne_Shift_coeff_DT
import Theorems.hex_56.hex_a8.Thm_GlobalTheory_MomOne_Shift_DT_sS_pow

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
theorem _root_.solution {ζ : ℂ_[q]} (h : ‖ζ - 1‖ < 1) {f : ℂ_[q]⟦X⟧} (hf : Bdd f) :
    DT (shiftS ζ f) = shiftS ζ (DT f) := by
  obtain ⟨B, hB⟩ := hf
  have hn1 : ∀ m : ℕ, ‖(m : ℂ_[q])‖ ≤ 1 := fun m => IsUltrametricDist.norm_natCast_le_one ℂ_[q] m
  have hB1 : ∀ m : ℕ, ‖coeff m f * (m : ℂ_[q])‖ ≤ B := fun m => by
    rw [norm_mul]
    nlinarith [hB m, hn1 m, norm_nonneg (coeff m f), norm_nonneg (m : ℂ_[q])]
  have hB2 : ∀ m : ℕ, ‖coeff (m + 1) f * ((m : ℂ_[q]) + 1)‖ ≤ B := fun m => by
    have h0 := hB1 (m + 1)
    push_cast at h0
    exact h0
  ext n
  have hk : ∀ m : ℕ, coeff (n + 1) (sS ζ ^ m) * ((n : ℂ_[q]) + 1) + coeff n (sS ζ ^ m) * n =
      (m : ℂ_[q]) * coeff n (sS ζ ^ (m - 1)) + (m : ℂ_[q]) * coeff n (sS ζ ^ m) := by
    intro m
    rw [← coeff_DT, DT_sS_pow, PowerSeries.coeff_C_mul, map_add, mul_add]
  have s0 := summable_term (a := fun m => coeff m f) h hB n
  have s1 := summable_term (a := fun m => coeff m f) h hB (n + 1)
  have s2 := summable_term (a := fun m => coeff m f * (m : ℂ_[q])) h hB1 n
  have s3 := summable_term (a := fun m => coeff (m + 1) f * ((m : ℂ_[q]) + 1)) h hB2 n
  have s4 : Summable fun m : ℕ => coeff m f * (m : ℂ_[q]) * coeff n (sS ζ ^ (m - 1)) := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa using s3
  rw [coeff_DT, coeff_shiftS, coeff_shiftS, coeff_shiftS]
  simp only [coeff_DT, add_mul]
  calc (∑' m, coeff m f * coeff (n + 1) (sS ζ ^ m)) * ((n : ℂ_[q]) + 1) +
        (∑' m, coeff m f * coeff n (sS ζ ^ m)) * n
      = ∑' m, (coeff m f * coeff (n + 1) (sS ζ ^ m) * ((n : ℂ_[q]) + 1) +
          coeff m f * coeff n (sS ζ ^ m) * n) := by
        rw [← tsum_mul_right, ← tsum_mul_right, ← Summable.tsum_add (s1.mul_right _) (s0.mul_right _)]
    _ = ∑' m, (coeff m f * (m : ℂ_[q]) * coeff n (sS ζ ^ (m - 1)) +
          coeff m f * (m : ℂ_[q]) * coeff n (sS ζ ^ m)) :=
        tsum_congr fun m => by linear_combination (coeff m f) * hk m
    _ = ∑' m, coeff m f * (m : ℂ_[q]) * coeff n (sS ζ ^ (m - 1)) +
          ∑' m, coeff m f * (m : ℂ_[q]) * coeff n (sS ζ ^ m) := s4.tsum_add s2
    _ = ∑' m, coeff (m + 1) f * ((m : ℂ_[q]) + 1) * coeff n (sS ζ ^ m) +
          ∑' m, coeff m f * (m : ℂ_[q]) * coeff n (sS ζ ^ m) := by
        rw [s4.tsum_eq_zero_add]
        simp
    _ = _ := (s3.tsum_add s2).symm
end GlobalTheory.MomOne.Shift

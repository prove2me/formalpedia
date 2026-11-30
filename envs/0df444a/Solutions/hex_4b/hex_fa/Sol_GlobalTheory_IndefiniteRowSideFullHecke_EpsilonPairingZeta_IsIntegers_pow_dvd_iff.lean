-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsIntegers.pow_dvd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:12:08.87914+00:00
-- url     : https://prove2.me/submissions/5017470c-af98-478c-8cc2-c1c879d9506d

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Theorems.hex_a6.hex_89.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_norm_p

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal Matrix
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
open GlobalTheory.PDivGroup GlobalTheory.Sandwich
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C]
  {O : Type} [CommRing O] [Algebra O C]
namespace GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
namespace IsIntegers
theorem _root_.solution (H : IsIntegers O C) (n : ℕ) (a : O) :
    (p : O) ^ n ∣ a ↔ ‖algebraMap O C a‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have hp : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := by have := (Fact.out : p.Prime).pos; positivity
  have hn : ‖(p : C) ^ n‖ = (p : ℝ)⁻¹ ^ n := by rw [norm_pow, norm_p]
  have h0 : (p : C) ^ n ≠ 0 := by rw [← norm_pos_iff, hn]; exact hp
  constructor
  · rintro ⟨b, rfl⟩
    rw [map_mul, map_pow, map_natCast, norm_mul, hn]
    exact mul_le_of_le_one_right hp.le ((H.mem_iff _).1 ⟨b, rfl⟩)
  · intro h
    obtain ⟨b, hb⟩ := (H.mem_iff (algebraMap O C a / (p : C) ^ n)).2
      (by rw [norm_div, hn, div_le_one hp]; exact h)
    refine ⟨b, H.inj ?_⟩
    rw [map_mul, map_pow, map_natCast, hb, mul_div_cancel₀ _ h0]
end IsIntegers
end GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta

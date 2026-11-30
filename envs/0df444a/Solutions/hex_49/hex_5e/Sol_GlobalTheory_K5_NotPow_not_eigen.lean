-- Prove2me | solution 1 for GlobalTheory.K5.NotPow.not_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:19:36.251906+00:00
-- url     : https://prove2.me/submissions/610edee3-8583-445e-ab87-c1cf1ebe9931

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_2a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsQDerivationCompletionZpStatement
import Definitions.hex_b4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationExtendPadicLaurentToClosureStatement
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationEqZeroOfIsAlgebraicOverPadicIntegersStatement
import Definitions.hex_f0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulMemSpanAlgebraicOverPadicIntegersStatement
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulLinearIndependentAlgebraicOverPadicInteStatement
import Definitions.hex_fa.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeNatCastCompletedLaurentRingOfPrimeStatement
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqPrimePowMulNotDvdCompletedLaurentStatement
import Definitions.hex_79.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QNotPthPowInClosureAlgebraicPadicInt
import Theorems.hex_67.hex_b4.Thm_GlobalTheory_K5_NotPow_primeP
import Theorems.hex_33.hex_0e.Thm_GlobalTheory_K5_NotPow_splitP
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.NotPow
namespace GlobalTheory.K5.NotPow
theorem _root_.solution (p : ℕ) [Fact p.Prime] (D : Derivation ℤ (O0 p) (O0 p)) (f g : O0 p)
    (hf : f ≠ 0) (hg : g ≠ 0) : (p : O0 p) * (g * D f - f * D g) ≠ g * f := by
  intro heq
  obtain ⟨a, f0, rfl, hf0⟩ := splitP p f hf
  obtain ⟨c, g0, rfl, hg0⟩ := splitP p g hg
  have hD : ∀ (k : ℕ) (y : O0 p), D ((p : O0 p) ^ k * y) = (p : O0 p) ^ k * D y := by
    intro k y
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    have : D (p : O0 p) = 0 := by
      have := D.map_algebraMap (p : ℤ)
      simpa using this
    simp [this]
  rw [hD, hD] at heq
  have hp0 : (p : O0 p) ≠ 0 := (primeP p).ne_zero
  have h2 : (p : O0 p) ^ (c + a) * ((p : O0 p) * (g0 * D f0 - f0 * D g0)) =
      (p : O0 p) ^ (c + a) * (g0 * f0) := by
    rw [pow_add]; linear_combination heq
  have h3 := mul_left_cancel₀ (pow_ne_zero _ hp0) h2
  have h4 : (p : O0 p) ∣ g0 * f0 := ⟨_, h3.symm⟩
  rcases (primeP p).dvd_or_dvd h4 with h | h
  · exact hg0 h
  · exact hf0 h
end GlobalTheory.K5.NotPow

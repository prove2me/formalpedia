-- Prove2me | solution 1 for GlobalTheory.T.smoothedEisensteinFx_sum_row_lifts_distribution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:57:55.841253+00:00
-- url     : https://prove2.me/submissions/d53f39a2-be36-4224-8074-d6785de0a73d

import Mathlib
import Definitions.hex_08.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedEisensteinFxSumRowLiftsDistribution
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_ca.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedEisensteinFxSumRowLiftsDistributionStatement
import Theorems.hex_45.hex_d6.Thm_GlobalTheory_KummerEisensteinGalois_RowFibre_smF_sum_lifts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois Finset
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (N n j : ℕ) (K : Type) [Field K] [CharZero K] (ζ : K) (c : ℤ) (x₁ x₂ : ZMod (p ^ n)) (u₁ u₂ w₁ w₂ : ℤ), IsPrimitiveRoot ζ (N * p ^ (n + 1)) → 0 < N → ¬ p ∣ N → 1 ≤ n → 1 ≤ j → ¬ (p : ℤ) ∣ c → ¬ p ∣ x₁.val → (p : ℤ) * u₁ ≡ w₁ [ZMOD N] → (p : ℤ) * u₂ ≡ w₂ [ZMOD N] → ∀ r : ℕ, ∑ y₁ ∈ (univ.filter (fun y : ZMod (p ^ (n + 1)) => ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) y = x₁)), ∑ y₂ ∈ (univ.filter (fun y : ZMod (p ^ (n + 1)) => ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) y = x₂)), smF c j (N * p ^ (n + 1)) ζ ((N : ℤ) * (y₁.val : ℤ) + (p : ℤ) ^ (n + 1) * u₁) ((N : ℤ) * (y₂.val : ℤ) + (p : ℤ) ^ (n + 1) * u₂) r = (p : K) ^ ((2 : ℤ) - (j : ℤ)) * vp p (smF c j (N * p ^ n) (ζ ^ p) ((N : ℤ) * (x₁.val : ℤ) + (p : ℤ) ^ n * w₁) ((N : ℤ) * (x₂.val : ℤ) + (p : ℤ) ^ n * w₂)) r := by
  first | exact @GlobalTheory.KummerEisensteinGalois.RowFibre.smF_sum_lifts | exact GlobalTheory.KummerEisensteinGalois.RowFibre.smF_sum_lifts | (intros; apply GlobalTheory.KummerEisensteinGalois.RowFibre.smF_sum_lifts <;> assumption)
end _root_.GlobalTheory.T

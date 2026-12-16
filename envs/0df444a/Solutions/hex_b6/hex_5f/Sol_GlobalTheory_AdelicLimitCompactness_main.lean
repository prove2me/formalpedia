-- Prove2me | solution 1 for GlobalTheory.AdelicLimitCompactness.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:50:42.601988+00:00
-- url     : https://prove2.me/submissions/dad96fff-c6d0-4200-8b94-8182086b7d63

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_1e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSpaceIntegers
import Theorems.hex_17.hex_a5.Thm_GlobalTheory_AdelicLimitCompactness_exists_adelic_limit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsDedekindDomain
open scoped TensorProduct
open GlobalTheory.LKTrip GlobalTheory.LKGeo GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.AdelicLimitCompactness
variable {p : ℕ}
variable [Fact p.Prime] (D : Datum p)
namespace GlobalTheory.AdelicLimitCompactness
theorem _root_.solution : ∀ (p : ℕ) [Fact (Nat.Prime p)] (D : Datum p) (g : ℕ → D.La →+ D.La),
    (∀ n m : ℕ, 0 < n → 0 < m → Nat.Coprime (n * m) p → ∀ x : D.La, ∃ z : D.La, g (n * m) x = g n x + n • z) →
    ∃ h₀ : Module.End (AfP p) (AfP p ⊗[ℚ] VQ D), (∀ v ∈ LaHat D, h₀ v ∈ LaHat D) ∧
      ∀ n : ℕ, 0 < n → Nat.Coprime n p → ∀ x : D.La, ∃ w ∈ LaHat D, h₀ (inAf D x) = inAf D (g n x) + n • w :=
  fun _ _ D g hg => exists_adelic_limit D g hg
end GlobalTheory.AdelicLimitCompactness

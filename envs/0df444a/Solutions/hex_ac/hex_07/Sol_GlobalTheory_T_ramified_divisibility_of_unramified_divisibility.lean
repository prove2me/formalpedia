-- Prove2me | solution 1 for GlobalTheory.T.ramified_divisibility_of_unramified_divisibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:07:36.359459+00:00
-- url     : https://prove2.me/submissions/07408a0a-7e18-4244-954b-2bb79cf6dfc8

import Mathlib
import Definitions.hex_0e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamifiedDivisibilityOfUnramifiedDivisibility
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_30.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamifiedDivisibilityOfUnramifiedDivisibilityStatement
import Theorems.hex_8e.hex_e1.Thm_GlobalTheory_KZ_ramified_divisible_of_unramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω] (v : Valuation Ω ℝ≥0) (ψ : O0 p →+* Ω) (E F : ℕ) (π : Ω) (κ : Fin F → Ω), 1 ≤ E → 0 < v (p : Ω) → v (p : Ω) < 1 → v π ^ E = v (p : Ω) → (∀ j, v (κ j) ≤ 1) → (∀ y, v (ψ y) ≤ 1) → (∀ b : Fin F → Lau p, v (∑ j, κ j * ψ (algebraMap (Lau p) (O0 p) (b j))) < 1 → ∀ j, (p : Lau p) ∣ b j) → ∀ b : Fin F → Fin E → Lau p, v (∑ j, ∑ s : Fin E, κ j * π ^ (s : ℕ) * ψ (algebraMap (Lau p) (O0 p) (b j s))) ≤ v (p : Ω) → ∀ j s, (p : Lau p) ∣ b j s := by
  first | exact @GlobalTheory.KZ.ramified_divisible_of_unramified | exact GlobalTheory.KZ.ramified_divisible_of_unramified | (intros; apply GlobalTheory.KZ.ramified_divisible_of_unramified <;> assumption)
end _root_.GlobalTheory.T

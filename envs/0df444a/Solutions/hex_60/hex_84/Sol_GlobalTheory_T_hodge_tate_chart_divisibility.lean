-- Prove2me | solution 1 for GlobalTheory.T.hodge_tate_chart_divisibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:49:45.184403+00:00
-- url     : https://prove2.me/submissions/c719a45d-9da8-4c1b-b8a3-e119478c56e1

import Mathlib
import Definitions.hex_b9.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartDivisibility
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_c9.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartDivisibilityStatement
import Theorems.hex_dd.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_HT_q_onto_eigenpart_mod_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A K : Type) [CommRing A] [Field K] [Algebra A K] [CharZero K] (hAK : Function.Injective (algebraMap A K)) (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (p R N : ℕ) [Fact p.Prime] (Ω : Type) [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω] (D : HTChart A K c p R N Ω) (κ : A) (σ : E →+* K) (m : ℕ), (∀ a : 𝓞 E, σ (a : E) ∈ (algebraMap A K).range) → κ * (p : A) ^ m ∣ (p : A) ^ R → (∀ x ∈ D.om, κ • x ∈ D.om') → (∀ x, D.q σ x ∈ D.omHT σ) ∧ (D.omHT σ).FG ∧ ∀ y ∈ D.omHT σ, ∃ x : Fin N → A, ∃ y' ∈ D.omHT σ, y = D.q σ x + ((p : A) ^ m) • y' := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HT.q_onto_eigenpart_mod_pow | exact GlobalTheory.CompanionTheory.Ar.HT.q_onto_eigenpart_mod_pow | (intros; apply GlobalTheory.CompanionTheory.Ar.HT.q_onto_eigenpart_mod_pow <;> assumption)
end _root_.GlobalTheory.T

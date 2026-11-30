-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BMid.exists_const_of_rho_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:54:58.37803+00:00
-- url     : https://prove2.me/submissions/9842cc1f-88aa-4c91-b34f-d3506affea94

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_ec.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRingHomPowPrimePow
import Definitions.hex_0f.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfFacts
import Definitions.hex_54.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqCOfToLaurentEqInvert
import Definitions.hex_f0.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConstOfRhoEq
import Theorems.hex_c7.hex_f4.Thm_GlobalTheory_CompanionTheory_Frobenius_exists_ringHom_pow_prime_pow
import Theorems.hex_2d.hex_2c.Thm_GlobalTheory_CompanionTheory_LaurSplit_exists_const_of_mem_span
import Theorems.hex_3e.hex_a9.Thm_GlobalTheory_CompanionTheory_PerfectRing_pf_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BMid
namespace GlobalTheory.CompanionTheory.BMid
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (K₁ : Type) [CommRing K₁] (K₂ : Type) [CommRing K₂] (K₃ : Type) [CommRing K₃] (f g : K) (i₁ : Polynomial K →+* K₁) (i₂ : Polynomial K →+* K₂) (i₃ : K[T;T⁻¹] →+* K₃) (ρ₁ : K₁ →+* K₃) (ρ₂ : K₂ →+* K₃), Pf p K → PQ p i₁ (Ideal.span {Polynomial.C f - Polynomial.X * Polynomial.C g}) → PQ p i₂ (Ideal.span {Polynomial.C g - Polynomial.X * Polynomial.C f}) → PQ p i₃ (Ideal.span {LaurentPolynomial.C f - LaurentPolynomial.T 1 * LaurentPolynomial.C g}) → (∀ α, ρ₁ (i₁ α) = i₃ (Polynomial.toLaurent α)) → (∀ β, ρ₂ (i₂ β) = i₃ (LaurentPolynomial.invert (Polynomial.toLaurent β))) → ∀ (b₁ : K₁) (b₂ : K₂), ρ₁ b₁ = ρ₂ b₂ → ∃ a : K, i₁ (Polynomial.C a) = b₁ ∧ i₂ (Polynomial.C a) = b₂ := by
  intro p _ K _ K₁ _ K₂ _ K₃ _ f g i₁ i₂ i₃ ρ₁ ρ₂ hK h₁ h₂ h₃ hρ₁ hρ₂ b₁ b₂ hb
  obtain ⟨k₁, α₁, hα₁⟩ := h₁.2 b₁
  obtain ⟨k₂, α₂, hα₂⟩ := h₂.2 b₂
  have e₁ : b₁ ^ p ^ (k₁ + k₂) = i₁ (α₁ ^ p ^ k₂) := by
    rw [pow_add, pow_mul, hα₁, map_pow]
  have e₂ : b₂ ^ p ^ (k₁ + k₂) = i₂ (α₂ ^ p ^ k₁) := by
    rw [add_comm, pow_add, pow_mul, hα₂, map_pow]
  generalize α₁ ^ p ^ k₂ = α at e₁
  generalize α₂ ^ p ^ k₁ = β at e₂
  generalize k₁ + k₂ = m at e₁ e₂
  have h30 : i₃ (Polynomial.toLaurent α - LaurentPolynomial.invert (Polynomial.toLaurent β)) = 0 := by
    rw [map_sub, ← hρ₁, ← hρ₂, ← e₁, ← e₂, map_pow, map_pow, hb, sub_self]
  obtain ⟨k, hk⟩ := (h₃.3 _).1 h30
  have hchar : (p : K[T;T⁻¹]) = 0 := by
    rw [← map_natCast (LaurentPolynomial.C : K →+* K[T;T⁻¹]) p, hK.1, map_zero]
  obtain ⟨Fr, hFr⟩ := GlobalTheory.CompanionTheory.Frobenius.exists_ringHom_pow_prime_pow p (K[T;T⁻¹]) hchar k
  have hx : (Polynomial.toLaurent α - LaurentPolynomial.invert (Polynomial.toLaurent β)) ^ p ^ k =
      Polynomial.toLaurent (α ^ p ^ k) - LaurentPolynomial.invert (Polynomial.toLaurent (β ^ p ^ k)) := by
    rw [← hFr, map_sub, hFr, hFr, map_pow, map_pow, map_pow]
  rw [hx] at hk
  obtain ⟨c, hc₁, hc₂⟩ := GlobalTheory.CompanionTheory.LaurSplit.exists_const_of_mem_span K f g _ _ hk
  have hz₁ : i₁ (α ^ p ^ k - Polynomial.C c) = 0 := (h₁.3 _).2 ⟨0, by simpa using hc₁⟩
  have hz₂ : i₂ (β ^ p ^ k - Polynomial.C c) = 0 := (h₂.3 _).2 ⟨0, by simpa using hc₂⟩
  rw [map_sub, sub_eq_zero, map_pow, ← e₁, ← pow_mul, ← pow_add] at hz₁
  rw [map_sub, sub_eq_zero, map_pow, ← e₂, ← pow_mul, ← pow_add] at hz₂
  obtain ⟨a, ha⟩ := (GlobalTheory.CompanionTheory.PerfectRing.pf_facts p K hK).2.2.1 (m + k) c
  have inj₁ := (GlobalTheory.CompanionTheory.PerfectRing.pf_facts p K₁ h₁.1).2.2.2.1
  have inj₂ := (GlobalTheory.CompanionTheory.PerfectRing.pf_facts p K₂ h₂.1).2.2.2.1
  refine ⟨a, inj₁ (m + k) _ _ ?_, inj₂ (m + k) _ _ ?_⟩
  · rw [← map_pow, ← map_pow, ha, hz₁]
  · rw [← map_pow, ← map_pow, ha, hz₂]
end GlobalTheory.CompanionTheory.BMid

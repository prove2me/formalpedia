-- Prove2me | solution 1 for GlobalTheory.fg_field_structure_specialisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:50:29.014205+00:00
-- url     : https://prove2.me/submissions/9b319aec-854c-4dd8-851c-f4e101670dbb

import Mathlib
import Definitions.hex_1e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranscendenceBasisAlgebraicStatement
import Definitions.hex_96.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementFiniteAlgebraicStatement
import Definitions.hex_fa.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicPolynomialPrimitiveOverBasisStatement
import Definitions.hex_08.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementCoordinatePolynomialsStatement
import Definitions.hex_2e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementDenominatorClearingStatement
import Definitions.hex_52.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSystemSpecialization
import Theorems.hex_50.hex_b0.Thm_GlobalTheory_T_exists_transcendence_basis_algebraic
import Theorems.hex_a0.hex_a9.Thm_GlobalTheory_T_monic_polynomial_primitive_over_basis
import Theorems.hex_6e.hex_0c.Thm_GlobalTheory_T_primitive_element_coordinate_polynomials
import Theorems.hex_7d.hex_d8.Thm_GlobalTheory_T_primitive_element_denominator_clearing
import Theorems.hex_fb.hex_7c.Thm_GlobalTheory_T_primitive_element_finite_algebraic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (k C : Type) [Field k] [CharZero k] [Field C] [Algebra k C] (m : ℕ) (a : Fin m → C), ∃ (d : ℕ) (t : Fin d → C) (θ : C) (P : Polynomial (MvPolynomial (Fin d) k)) (Δ : MvPolynomial (Fin d) k) (Q : Fin m → Polynomial (MvPolynomial (Fin d) k)), P.Monic ∧ Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ P = 0 ∧ MvPolynomial.aeval t Δ ≠ 0 ∧ (∀ j, Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ (Q j) = MvPolynomial.aeval t Δ * a j) ∧ ∀ (B : Type) [Field B] [Algebra k B] (t' : Fin d → B) (θ' : B), MvPolynomial.aeval t' Δ ≠ 0 → Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' P = 0 → ∃ f : Algebra.adjoin k (Set.range a) →ₐ[k] B, ∀ j, Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' (Q j) = MvPolynomial.aeval t' Δ * f ⟨a j, Algebra.subset_adjoin (Set.mem_range_self j)⟩ := by
  intro k C _ _ _ _ m a
  obtain ⟨d, t, ht, halg⟩ := GlobalTheory.T.exists_transcendence_basis_algebraic k C m a
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap k C).injective
  obtain ⟨α, hα, hαa⟩ := GlobalTheory.T.primitive_element_finite_algebraic (IntermediateField.adjoin k (Set.range t)) C m a halg
  obtain ⟨θ, P, hPm, hP0, hθ, hαθ, hdvd⟩ := GlobalTheory.T.monic_polynomial_primitive_over_basis k C d t α ht hα
  have hx : ∀ j, a j ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range t)) {θ} := by
    intro j
    exact (IntermediateField.adjoin_simple_le_iff.mpr hαθ) (hαa j)
  obtain ⟨Δ, Q, hΔ, hQ⟩ := GlobalTheory.T.primitive_element_coordinate_polynomials k C d m t θ a hθ hx
  exact ⟨d, t, θ, P, Δ, Q, hPm, hP0, hΔ, hQ, fun B _ _ t' θ' h1 h2 =>
    GlobalTheory.T.primitive_element_denominator_clearing k C m d a t θ P Δ Q hΔ hQ hdvd B t' θ' h1 h2⟩
end GlobalTheory

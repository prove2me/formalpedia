-- Prove2me | solution 1 for GlobalTheory.specialisation_clear_denominators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:37:37.765697+00:00
-- url     : https://prove2.me/submissions/498ccc6c-c6d5-4ceb-8401-3338575489ea

import Mathlib
import Definitions.hex_b1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementDenominatorClearing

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
theorem _root_.solution {k C : Type} [Field k] [Field C] [Algebra k C] {m d : ℕ}
    (a : Fin m → C) (t : Fin d → C) (θ : C) (Δ : MvPolynomial (Fin d) k)
    (Q : Fin m → Polynomial (MvPolynomial (Fin d) k))
    (hQ : ∀ j, Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ (Q j) = MvPolynomial.aeval t Δ * a j)
    {B : Type} [Field B] [Algebra k B] (t' : Fin d → B) (θ' : B) (b : Fin m → B)
    (hb : ∀ j, Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' (Q j) = MvPolynomial.aeval t' Δ * b j)
    (H : MvPolynomial (Fin m) k) :
    ∃ (N : ℕ) (R : Polynomial (MvPolynomial (Fin d) k)),
      Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ R =
          MvPolynomial.aeval t Δ ^ N * MvPolynomial.aeval a H ∧
      Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' R =
          MvPolynomial.aeval t' Δ ^ N * MvPolynomial.aeval b H := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, Polynomial.C (MvPolynomial.C c), ?_, ?_⟩ <;> simp
  | add p q hp hq =>
    obtain ⟨N1, R1, h1, h1'⟩ := hp
    obtain ⟨N2, R2, h2, h2'⟩ := hq
    refine ⟨N1 + N2, R1 * Polynomial.C Δ ^ N2 + R2 * Polynomial.C Δ ^ N1, ?_, ?_⟩
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
        h1, h2, map_add]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      ring
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
        h1', h2', map_add]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      ring
  | mul_X p j hp =>
    obtain ⟨N, R, h, h'⟩ := hp
    refine ⟨N + 1, R * Q j, ?_, ?_⟩
    · rw [Polynomial.eval₂_mul, h, hQ]
      simp only [map_mul, MvPolynomial.aeval_X]
      ring
    · rw [Polynomial.eval₂_mul, h', hb]
      simp only [map_mul, MvPolynomial.aeval_X]
      ring
end GlobalTheory

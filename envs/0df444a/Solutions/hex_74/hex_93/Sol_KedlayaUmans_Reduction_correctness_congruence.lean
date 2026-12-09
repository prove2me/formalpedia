-- Prove2me | solution 1 for KedlayaUmans.Reduction.correctness_congruence
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:05:58.8819+00:00
-- url     : https://prove2.me/submissions/64b7c37a-fec1-4bfb-8341-44a1e19d3417

import Mathlib
import Definitions.hex_dc.hex_5a.Def_KedlayaUmans_Reduction_Algorithm
import Theorems.hex_e6.hex_cb.Thm_KedlayaUmans_Reduction_inverse_kronecker

namespace KUSolCC
open Polynomial KedlayaUmans.Reduction

lemma monic_q {R : Type*} [CommRing R] (h : R[X]) (hlc : IsUnit h.leadingCoeff) :
    (h * C (Ring.inverse h.leadingCoeff)).Monic := by
  rw [mul_comm]
  apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
  exact Ring.inverse_mul_cancel _ hlc

lemma dvd_sub_modLc {R : Type*} [CommRing R] (p h : R[X]) (hlc : IsUnit h.leadingCoeff) :
    h ∣ p - modLc p h := by
  unfold modLc
  have hq := monic_q h hlc
  have := Polynomial.modByMonic_add_div p (h * C (Ring.inverse h.leadingCoeff))
  refine ⟨C (Ring.inverse h.leadingCoeff) * (p /ₘ (h * C (Ring.inverse h.leadingCoeff))), ?_⟩
  linear_combination this.symm

end KUSolCC

open KedlayaUmans.Reduction Polynomial in
theorem solution {R : Type*} [CommRing R] {m d d₀ : ℕ}
    (hd₀ : 2 ≤ d₀) (hd₀d : d₀ < d)
    (f : MvPolynomial (Fin m) R) (hf : ∀ i, f.degreeOf i ≤ d - 1)
    (g : Fin m → R[X]) (h : R[X]) (hlc : IsUnit h.leadingCoeff) :
    h ∣ MvPolynomial.aeval (step2 d₀ d g h) (step1 d₀ d f) - MvPolynomial.aeval g f := by
  set I : Ideal R[X] := Ideal.span {h}
  let π : R[X] →ₐ[R] R[X] ⧸ I := Ideal.Quotient.mkₐ R I
  have key : ∀ a b : R[X], π a = π b → h ∣ a - b := by
    intro a b hab
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    exact hab
  apply key
  -- π (step2 ij) = π (g ^ _)
  have h2 : (fun ij => π (step2 d₀ d g h ij)) =
      (fun ij : Fin m × Fin (ell d₀ d) => π (g ij.1 ^ (d₀ ^ (ij.2 : ℕ)))) := by
    funext ij
    show Ideal.Quotient.mk I _ = Ideal.Quotient.mk I _
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have := KUSolCC.dvd_sub_modLc (g ij.1 ^ (d₀ ^ (ij.2 : ℕ))) h hlc
    rw [← dvd_neg, neg_sub]
    exact this
  have e1 : π (MvPolynomial.aeval (step2 d₀ d g h) (step1 d₀ d f)) =
      MvPolynomial.aeval (fun ij => π (step2 d₀ d g h ij)) (step1 d₀ d f) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rw [e1, h2]
  -- inverse Kronecker
  have hf' : ∀ i, f.degreeOf i ≤ d₀ ^ (ell d₀ d) - 1 := by
    intro i
    have := Nat.le_pow_clog (by omega : 1 < d₀) d
    unfold ell; have := hf i; omega
  have hk := inverse_kronecker d₀ (ell d₀ d) hd₀ f hf'
  have e2 : MvPolynomial.aeval g f =
      MvPolynomial.aeval (fun ij : Fin m × Fin (ell d₀ d) => g ij.1 ^ (d₀ ^ (ij.2 : ℕ)))
        (psi d₀ (ell d₀ d) f) := by
    conv_lhs => rw [← hk]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
    ext1 ij
    simp
  rw [e2, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

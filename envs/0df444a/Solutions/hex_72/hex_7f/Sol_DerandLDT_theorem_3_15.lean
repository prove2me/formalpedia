-- Prove2me | solution 1 for DerandLDT.theorem_3_15
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:42:55.934858+00:00
-- url     : https://prove2.me/submissions/d7564eb9-d93f-42ed-833d-fe0beaa21fc6

import Definitions.hex_bb.hex_9f.Def_DerandLDT_newtonApprox

set_option autoImplicit false

universe u

namespace Sol
open Polynomial DerandLDT

variable {K : Type u} [Field K]

lemma X_dvd_iff_eval (p : K[X]) : X ∣ p ↔ p.eval 0 = 0 := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]

lemma eval_congr0 (Q : K[X][X]) (Φ : K[X]) (a : K) (h : X ∣ Φ - C a) :
    (Q.eval Φ).eval 0 = (Q.eval (C a)).eval 0 := by
  have h1 : Φ - C a ∣ Q.eval Φ - Q.eval (C a) := sub_dvd_eval_sub Φ (C a) Q
  have h2 := (X_dvd_iff_eval _).1 (h.trans h1)
  rw [eval_sub] at h2; exact sub_eq_zero.1 h2

lemma props (P : K[X][X]) (a : K)
    (h0 : (P.eval (C a)).eval 0 = 0) (h1 : ((derivative P).eval (C a)).eval 0 ≠ 0) :
    ∀ k : ℕ, (X : K[X]) ^ (k + 1) ∣ P.eval (newtonApprox P a k) ∧
        (X : K[X]) ∣ newtonApprox P a k - C a ∧ (newtonApprox P a k).natDegree ≤ k
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · simp only [newtonApprox]; rw [zero_add, pow_one, X_dvd_iff_eval]; exact h0
    · simp [newtonApprox]
    · simp [newtonApprox]
  | k + 1 => by
    obtain ⟨i1, i2, i3⟩ := props P a h0 h1 k
    have hN : newtonApprox P a (k + 1) = (newtonApprox P a k -
          C (((derivative P).eval (C a)).eval 0)⁻¹ * P.eval (newtonApprox P a k)) %ₘ
        X ^ (k + 2) := rfl
    generalize newtonApprox P a (k + 1) = N at hN ⊢
    generalize newtonApprox P a k = Φ at hN i1 i2 i3 ⊢
    generalize hα : ((derivative P).eval (C a)).eval 0 = α at hN h1
    have hmon : (X ^ (k + 2) : K[X]).Monic := monic_X_pow _
    have hdecomp := modByMonic_add_div (Φ - C α⁻¹ * P.eval Φ) (X ^ (k + 2))
    rw [← hN] at hdecomp
    generalize (Φ - C α⁻¹ * P.eval Φ) /ₘ X ^ (k + 2) = Q at hdecomp
    have hinv : (C α * C α⁻¹ : K[X]) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ h1, C_1]
    have hδ1 : N - Φ = - C α⁻¹ * P.eval Φ - X ^ (k + 2) * Q := by
      linear_combination hdecomp
    have hδdvd : (X : K[X]) ^ (k + 1) ∣ N - Φ := by
      rw [hδ1]; apply dvd_sub
      · exact Dvd.dvd.mul_left i1 _
      · exact Dvd.dvd.mul_right (pow_dvd_pow X (by omega)) _
    obtain ⟨c, hc⟩ := binomExpansion P Φ (N - Φ)
    have hNΦ : N = Φ + (N - Φ) := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hNΦ, hc]
      have hG : (X : K[X]) ∣ (derivative P).eval Φ - C α := by
        rw [X_dvd_iff_eval, eval_sub, eval_C, eval_congr0 _ _ _ i2, hα]; exact sub_self _
      obtain ⟨G, hG⟩ := hG
      obtain ⟨d, hd⟩ := hδdvd
      have e2 : C α * (N - Φ) = - P.eval Φ - C α * X ^ (k + 2) * Q := by
        rw [hδ1]; linear_combination (- P.eval Φ) * hinv
      refine ⟨- Q * C α + G * d + c * d ^ 2 * X ^ k, ?_⟩
      linear_combination e2 + (N - Φ) * hG + (X * G + c * ((N - Φ) + X ^ (k + 1) * d)) * hd
    · have : N - C a = (Φ - C a) + (N - Φ) := by ring
      rw [this]; exact dvd_add i2 ((dvd_pow_self X (by omega)).trans hδdvd)
    · rw [hN]
      have := natDegree_modByMonic_lt (Φ - C α⁻¹ * P.eval Φ) hmon (by
        intro h; have := congrArg natDegree h; simp at this)
      rw [natDegree_X_pow] at this
      omega

lemma uniq (P : K[X][X]) (a : K)
    (h0 : (P.eval (C a)).eval 0 = 0) (h1 : ((derivative P).eval (C a)).eval 0 ≠ 0) (k : ℕ)
    (Ψ : K[X]) (hΨ1 : (X : K[X]) ^ (k + 1) ∣ P.eval Ψ) (hΨ2 : (X : K[X]) ∣ Ψ - C a)
    (hΨ3 : Ψ.natDegree ≤ k) : Ψ = newtonApprox P a k := by
  obtain ⟨i1, i2, i3⟩ := props P a h0 h1 k
  generalize newtonApprox P a k = Φ at i1 i2 i3 ⊢
  obtain ⟨c, hc⟩ := binomExpansion P Φ (Ψ - Φ)
  have hΨ : Φ + (Ψ - Φ) = Ψ := by ring
  rw [hΨ] at hc
  have hXD : (X : K[X]) ∣ Ψ - Φ := by
    have : Ψ - Φ = (Ψ - C a) - (Φ - C a) := by ring
    rw [this]; exact dvd_sub hΨ2 i2
  have hdvd : (X : K[X]) ^ (k + 1) ∣ (Ψ - Φ) * ((derivative P).eval Φ + c * (Ψ - Φ)) := by
    have : (Ψ - Φ) * ((derivative P).eval Φ + c * (Ψ - Φ)) = P.eval Ψ - P.eval Φ := by
      rw [hc]; ring
    rw [this]; exact dvd_sub hΨ1 i1
  have hG0 : ((derivative P).eval Φ + c * (Ψ - Φ)).eval 0 ≠ 0 := by
    rw [eval_add, eval_mul, (X_dvd_iff_eval (Ψ - Φ)).1 hXD, mul_zero, add_zero,
      eval_congr0 _ _ _ i2]
    exact h1
  have hcop : IsCoprime ((X : K[X]) ^ (k + 1)) ((derivative P).eval Φ + c * (Ψ - Φ)) := by
    apply IsCoprime.pow_left
    exact (irreducible_X.coprime_iff_not_dvd).2 (fun h => hG0 ((X_dvd_iff_eval _).1 h))
  have hD' : (X : K[X]) ^ (k + 1) ∣ Ψ - Φ := hcop.dvd_of_dvd_mul_right hdvd
  have hD0 : Ψ - Φ = 0 := by
    by_contra hne
    have h3 := natDegree_le_of_dvd hD' hne
    rw [natDegree_X_pow] at h3
    have : (Ψ - Φ).natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le hΨ3 i3)
    omega
  exact sub_eq_zero.1 hD0

end Sol

open Polynomial DerandLDT in
theorem solution (K : Type u) [Field K] (P : K[X][X]) (a : K)
    (h0 : (P.eval (C a)).eval 0 = 0) (h1 : ((derivative P).eval (C a)).eval 0 ≠ 0)
    (k : ℕ) (hk : 1 ≤ k) :
    ((X : K[X]) ^ (k + 1) ∣ P.eval (newtonApprox P a k) ∧
        (X : K[X]) ∣ newtonApprox P a k - C a ∧ (newtonApprox P a k).natDegree ≤ k) ∧
      ∀ Ψ : K[X], (X : K[X]) ^ (k + 1) ∣ P.eval Ψ → (X : K[X]) ∣ Ψ - C a →
        Ψ.natDegree ≤ k → Ψ = newtonApprox P a k :=
  ⟨Sol.props P a h0 h1 k, fun Ψ h2 h3 h4 => Sol.uniq P a h0 h1 k Ψ h2 h3 h4⟩

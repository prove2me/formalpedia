-- Prove2me | solution 1 for MixedTomoReduction.theorem_1_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:17:53.456729+00:00
-- url     : https://prove2.me/submissions/9ff2fd92-16a4-4276-8184-ad5c10d8135d

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators
import Theorems.hex_45.hex_a0.Thm_MixedTomoReduction_lemma_5_7
import Theorems.hex_6b.hex_5e.Thm_MixedTomoReduction_lemma_5_8

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

open MixedTomoReduction

namespace T15

lemma unit_sum {d : ℕ} (φ : Fin d → ℂ) (hφ : IsUnitVec φ) :
    ∑ k, φ k * star (φ k) = 1 := by
  have h : ∑ k, ((‖φ k‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum]; unfold IsUnitVec at hφ; rw [hφ]; simp
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma tP_pure_eq {d n : ℕ} (φ : Fin d → ℂ) (p q : Word (Fin d) n) :
    tensorPower n (MixedCloning.Optimal.pure φ) p q = ∏ t, (φ (p t) * star (φ (q t))) := by
  simp only [tensorPower, MixedCloning.Optimal.pure, RCLike.star_def]

lemma perm_mul_apply {d n : ℕ} (π : Equiv.Perm (Fin n)) (M : Op (Word (Fin d) n))
    (x y : Word (Fin d) n) : (permMatrix (a := Fin d) n π * M) x y = M (x ∘ π) y := by
  rw [mul_apply]
  rw [Finset.sum_eq_single (x ∘ π)]
  · unfold permMatrix
    rw [if_pos (by funext t; simp), one_mul]
  · intro w _ hw
    unfold permMatrix
    rw [if_neg, zero_mul]
    intro h
    apply hw
    rw [h]
    funext t
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma isSymState_pure {d n : ℕ} (φ : Fin d → ℂ) (hφ : IsUnitVec φ) :
    IsSymState n (tensorPower n (MixedCloning.Optimal.pure φ)) := by
  set v : Word (Fin d) n → ℂ := fun i => ∏ t, φ (i t) with hv
  have hvec : tensorPower n (MixedCloning.Optimal.pure φ) = vecMulVec v (star v) := by
    ext p q
    rw [tP_pure_eq, vecMulVec_apply, Finset.prod_mul_distrib]
    simp only [hv, Pi.star_apply, star_prod]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hvec]; exact posSemidef_vecMulVec_self_star v
  · unfold Matrix.trace
    simp only [Matrix.diag, tP_pure_eq]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (k : Fin d) => φ k * star (φ k)), unit_sum φ hφ,
      Finset.prod_const_one]
  · have hP : ∀ σ : Equiv.Perm (Fin n), permMatrix (a := Fin d) n σ *
        tensorPower n (MixedCloning.Optimal.pure φ) = tensorPower n (MixedCloning.Optimal.pure φ) := by
      intro σ
      ext x y
      rw [perm_mul_apply, tP_pure_eq, tP_pure_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      exact Equiv.prod_comp σ (fun t => φ (x t))
    unfold symProjector
    rw [Matrix.smul_mul, Finset.sum_mul]
    simp only [hP]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_smul]

lemma marginal1_pure {d n : ℕ} (hn : 1 ≤ n) (φ : Fin d → ℂ) (hφ : IsUnitVec φ) :
    marginal1 (tensorPower n (MixedCloning.Optimal.pure φ)) = MixedCloning.Optimal.pure φ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  ext a b
  unfold marginal1 ofOne marginal
  have hm : m + 1 - 1 = m := by omega
  simp only [tP_pure_eq]
  have key : ∀ z : Word (Fin d) (m + 1 - 1), ∏ t : Fin (m + 1),
      (φ (joinAt 1 (fun _ => a) z t) * star (φ (joinAt 1 (fun _ => b) z t))) =
      (φ a * star (φ b)) * ∏ s : Fin m, (φ (z ⟨s.val, by omega⟩) * star (φ (z ⟨s.val, by omega⟩))) := by
    intro z
    rw [Fin.prod_univ_succ]
    congr 1
  simp only [key, ← Finset.mul_sum]
  rw [MixedCloning.Optimal.pure, ← RCLike.star_def]
  have hs : ∑ z : Word (Fin d) (m + 1 - 1), ∏ s : Fin m,
      (φ (z ⟨s.val, by omega⟩) * star (φ (z ⟨s.val, by omega⟩))) = 1 := by
    have e : Word (Fin d) (m + 1 - 1) = Word (Fin d) m := by rw [hm]
    rw [show (∑ z : Word (Fin d) (m + 1 - 1), ∏ s : Fin m,
        (φ (z ⟨s.val, by omega⟩) * star (φ (z ⟨s.val, by omega⟩)))) =
        ∑ z : Word (Fin d) m, ∏ s : Fin m, (φ (z s) * star (φ (z s))) from by
      refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hm) (Equiv.refl _)) _ _ (fun z => ?_)
      refine Finset.prod_congr rfl fun s _ => ?_
      simp [Equiv.arrowCongr_apply, finCongr]]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (k : Fin d) => φ k * star (φ k)), unit_sum φ hφ,
      Finset.prod_const_one]
  rw [hs, mul_one]

lemma marginal2_pure {d n : ℕ} (hn : 2 ≤ n) (φ : Fin d → ℂ) (hφ : IsUnitVec φ) :
    marginal 2 (tensorPower n (MixedCloning.Optimal.pure φ)) =
      tensor2 (MixedCloning.Optimal.pure φ) (MixedCloning.Optimal.pure φ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  ext w w'
  unfold marginal
  have hm : m + 2 - 2 = m := by omega
  simp only [tP_pure_eq]
  have key : ∀ z : Word (Fin d) (m + 2 - 2), ∏ t : Fin (m + 2),
      (φ (joinAt 2 w z t) * star (φ (joinAt 2 w' z t))) =
      ((φ (w 0) * star (φ (w' 0))) * (φ (w 1) * star (φ (w' 1)))) *
        ∏ s : Fin m, (φ (z ⟨s.val, by omega⟩) * star (φ (z ⟨s.val, by omega⟩))) := by
    intro z
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
    congr 1
  simp only [key, ← Finset.mul_sum]
  have hs : ∑ z : Word (Fin d) (m + 2 - 2), ∏ s : Fin m,
      (φ (z ⟨s.val, by omega⟩) * star (φ (z ⟨s.val, by omega⟩))) = 1 := by
    rw [show (∑ z : Word (Fin d) (m + 2 - 2), ∏ s : Fin m,
        (φ (z ⟨s.val, by omega⟩) * star (φ (z ⟨s.val, by omega⟩)))) =
        ∑ z : Word (Fin d) m, ∏ s : Fin m, (φ (z s) * star (φ (z s))) from by
      refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hm) (Equiv.refl _)) _ _ (fun z => ?_)
      refine Finset.prod_congr rfl fun s _ => ?_
      simp [Equiv.arrowCongr_apply, finCongr]]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (k : Fin d) => φ k * star (φ k)), unit_sum φ hφ,
      Finset.prod_const_one]
  rw [hs, mul_one]
  simp only [tensor2, MixedCloning.Optimal.pure, RCLike.star_def]

end T15

open T15 in
/-- Theorem 1.5 (p. 7): moments of the Grier–Pashayan–Schaeffer estimator on a pure state.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem solution (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) :
    hayashiMean n (tensorPower n (pure ψ)) (gpsEst n) = pure ψ ∧
    ∃ Lower ∈ SoS (Fin d),
      hayashiMean n (tensorPower n (pure ψ)) (fun v => tensor2 (gpsEst n v) (gpsEst n v)) =
        (((n : ℂ) - 1) / n) • tensor2 (pure ψ) (pure ψ) +
          ((n : ℂ)⁻¹) • ((tensor2 (pure ψ) 1 + tensor2 1 (pure ψ)) * swapOp (Fin d)) +
          (((n : ℂ) ^ 2)⁻¹) • swapOp (Fin d) - Lower := by
  have hS := isSymState_pure (n := n) ψ hψ
  refine ⟨?_, ?_⟩
  · rw [MixedTomoReduction.lemma_5_7 d n hd hn _ hS, marginal1_pure hn ψ hψ]
  · obtain ⟨Lower, hL, heq⟩ := MixedTomoReduction.lemma_5_8 d n hd hn _ hS
    refine ⟨Lower, hL, ?_⟩
    rw [heq, marginal1_pure hn ψ hψ]
    congr 3
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have : n = 1 := by omega
      subst this
      simp
    · rw [marginal2_pure h2 ψ hψ]

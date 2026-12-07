-- Prove2me | solution 1 for SignOpNorm.prop10_k_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-07T19:26:32.022749+00:00
-- url     : https://prove2.me/submissions/3d299f13-ab58-4e9f-b5c1-710b17dd86f4

import Theorems.hex_1a.hex_7d.Thm_SignOpNorm_lemma4_C1_lipschitz
import Theorems.hex_0b.hex_2c.Thm_SignOpNorm_lemma7_core_estimate
import Theorems.hex_3c.hex_ec.Thm_SignOpNorm_lemma8_landau
open SignOpNorm

theorem solution (f : ℝ → ℝ) (hf : IsCk 2 f) (a b c : ℝ)
    (ha : ∀ x ∈ I, |f x| ≤ a) (hb : ∀ x ∈ I, |iderivI 1 f x| ≤ b)
    (hc : ∀ x ∈ I, |iderivI 2 f x| ≤ c) :
    2 * |J f| ≤ a + b + c ∧
    (2 * |J f| = a + b + c →
      c = 0 ∧ a = b ∧ ((∀ x ∈ I, f x = b * x) ∨ (∀ x ∈ I, f x = -b * x))) := by
  have h0I : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have h1I : (1 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hm1I : (-1 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hf1 : IsCk 1 f :=
    (show ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) f I from hf).of_le (by norm_num)
  have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hc 0 h0I)
  -- Lipschitz constants `b` (hypothesis) and `a + c` (Lemma 8), via Lemma 4.
  have hLip : ∀ L, (∀ x ∈ I, |iderivI 1 f x| ≤ L) →
      ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ L * |x - y| :=
    fun L hL x hx y hy => (lemma4_C1_lipschitz f hf1 L hL y hy x hx).2
  have hLb := hLip b hb
  have hLac := hLip (a + c) (lemma8_landau f hf a c ha hc)
  -- The same for `-f`.
  have negLip : ∀ L, (∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ L * |x - y|) →
      ∀ x ∈ I, ∀ y ∈ I, |(fun x => -f x) x - (fun x => -f x) y| ≤ L * |x - y| :=
    fun L h x hx y hy => by
      show |-f x - -f y| ≤ L * |x - y|
      rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]
      exact h x hx y hy
  have han : ∀ x ∈ I, |(fun x => -f x) x| ≤ a := fun x hx => by
    show |-f x| ≤ a
    rw [abs_neg]
    exact ha x hx
  have hJneg : J (fun x => -f x) = -J f := by
    unfold J
    simp only [mul_neg, intervalIntegral.integral_neg]
  -- Lemma 7, four times: `±J(f) ≤ b` and `±J(f) ≤ a + c`.
  obtain ⟨-, -, -, ⟨-, -, -, hJb⟩, hEb, -⟩ := lemma7_core_estimate f a b ha hLb
  obtain ⟨-, -, -, ⟨-, -, -, hJac⟩, -, -⟩ := lemma7_core_estimate f a (a + c) ha hLac
  obtain ⟨-, -, -, ⟨-, -, -, hJbn⟩, hEbn, -⟩ :=
    lemma7_core_estimate (fun x => -f x) a b han (negLip b hLb)
  obtain ⟨-, -, -, ⟨-, -, -, hJacn⟩, -, -⟩ :=
    lemma7_core_estimate (fun x => -f x) a (a + c) han (negLip _ hLac)
  rw [hJneg] at hJbn hJacn hEbn
  refine ⟨?_, fun heq => ?_⟩
  · rcases abs_cases (J f) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  · have a1 := abs_le.mp (ha 1 h1I)
    have a2 := abs_le.mp (ha (-1) hm1I)
    rcases abs_cases (J f) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h] at heq
      have hJ : J f = b := by linarith
      have hlin := hEb hJ
      have e1 := hlin 1 h1I
      have e2 := hlin (-1) hm1I
      have hc00 : c = 0 := by linarith
      have hf0 : f 0 = 0 := by linarith
      refine ⟨hc00, by linarith, Or.inl fun x hx => ?_⟩
      rw [hlin x hx, hf0, zero_add]
    · rw [h] at heq
      have hJ : -J f = b := by linarith
      have hlin := hEbn hJ
      have e1 : -f 1 = -f 0 + b * 1 := hlin 1 h1I
      have e2 : -f (-1) = -f 0 + b * (-1) := hlin (-1) hm1I
      have hc00 : c = 0 := by linarith
      have hf0 : f 0 = 0 := by linarith
      refine ⟨hc00, by linarith, Or.inr fun x hx => ?_⟩
      have e : -f x = -f 0 + b * x := hlin x hx
      linarith

-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_25_color_class_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:19:36.39012+00:00
-- url     : https://prove2.me/submissions/41bb6441-5690-4eae-8219-02ee6dd66f18

import Mathlib

set_option autoImplicit false

theorem solution {n : ℕ} (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ) (s₁ s₂ : ℂ) (h₁ : s₁ ∈ Φ)
    (h₂ : s₂ ∈ Φ) (h12 : s₁ ≠ s₂) (p q r b : Fin n) (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q)
    (hmatch : ∃ σ : Fin n → Fin n, ∀ s ∈ Φ, (∃ x : Fin n → Bool,
        f (Function.update (Function.update x p false) q false) -
          s * f (Function.update (Function.update x p true) q true) ≠ 0) →
      ∀ x : Fin n → Bool,
        (f (Function.update (Function.update x p false) q false) -
            s * f (Function.update (Function.update x p true) q true) ≠ 0 ↔
          ∀ a, a ≠ p → a ≠ q → x a = x (σ a)))
    (x₀ : Fin n → Bool) (hx₀ : f x₀ ≠ 0)
    (hZ : ∀ x, f x ≠ 0 → x p ≠ x b ∧ x q ≠ x b ∧ x r ≠ x b) : False := by
  have hpq_eq : ∀ x, f x ≠ 0 → x p = x q := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := hZ x hx
    revert h1 h2; cases x p <;> cases x q <;> cases x b <;> simp
  obtain ⟨σ, hσ⟩ := hmatch
  -- some phase contraction on `p, q` is nonzero
  have hnz : ∃ s ∈ Φ, ∃ x : Fin n → Bool,
      f (Function.update (Function.update x p false) q false) -
        s * f (Function.update (Function.update x p true) q true) ≠ 0 := by
    by_contra hc
    push Not at hc
    have e1 := hc s₁ h₁ x₀
    have e2 := hc s₂ h₂ x₀
    have hB : (s₂ - s₁) * f (Function.update (Function.update x₀ p true) q true) = 0 := by
      linear_combination e1 - e2
    have hl1 : f (Function.update (Function.update x₀ p true) q true) = 0 :=
      (mul_eq_zero.mp hB).resolve_left (sub_ne_zero.mpr (Ne.symm h12))
    have hl0 : f (Function.update (Function.update x₀ p false) q false) = 0 := by
      rw [hl1, mul_zero, sub_zero] at e1; exact e1
    have hself : Function.update (Function.update x₀ p (x₀ p)) q (x₀ q) = x₀ := by
      rw [Function.update_eq_self, Function.update_eq_self]
    apply hx₀
    rw [← hself, ← hpq_eq x₀ hx₀]
    rcases hb : x₀ p with _ | _
    · exact hl0
    · exact hl1
  obtain ⟨s, hs, hne⟩ := hnz
  -- its support is the matching coset, which contains the all-zero residual string
  have h0 := (hσ s hs hne (fun _ => false)).mpr (fun _ _ _ => rfl)
  have hlift : ∃ c : Bool,
      f (Function.update (Function.update (fun _ : Fin n => false) p c) q c) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h0
    rw [hc false, hc true, mul_zero, sub_zero]
  obtain ⟨c, hc⟩ := hlift
  have hr : Function.update (Function.update (fun _ : Fin n => false) p c) q c r = false := by
    rw [Function.update_of_ne hrq, Function.update_of_ne hrp]
  have hb : Function.update (Function.update (fun _ : Fin n => false) p c) q c b = false := by
    rw [Function.update_of_ne hbq, Function.update_of_ne hbp]
  exact (hZ _ hc).2.2 (by rw [hr, hb])

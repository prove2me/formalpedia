-- Prove2me | solution 1 for FullHolant.Supplement.theorem_F_6_27_step1_constant_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:16.880521+00:00
-- url     : https://prove2.me/submissions/15fc0ad7-2133-4eb0-8b16-8e76c2f1a5e6

import Mathlib

set_option autoImplicit false

namespace FullHolantF627S1

theorem e2_apply {n : ℕ} (p q k : Fin n) :
    Function.update (Function.update (fun _ : Fin n => false) p true) q true k = true ↔
      k = p ∨ k = q := by
  by_cases hq : k = q
  · subst hq; simp
  · by_cases hp : k = p
    · subst hp; simp [Function.update_of_ne hq]
    · simp [Function.update_of_ne hq, Function.update_of_ne hp, hp, hq]

end FullHolantF627S1

open FullHolantF627S1 in
theorem solution {n : ℕ} (hn : 5 ≤ n) (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ)
    (hΦ0 : ∀ s ∈ Φ, s ≠ 0) (s₁ s₂ : ℂ) (h₁ : s₁ ∈ Φ) (h₂ : s₂ ∈ Φ) (h₁₂ : s₁ ≠ s₂)
    (hnz : ∀ i j : Fin n, i ≠ j → ∃ s ∈ Φ, ∃ x : Fin n → Bool,
      f (Function.update (Function.update x i false) j false) -
        s * f (Function.update (Function.update x i true) j true) ≠ 0)
    (hmatch : ∀ i j : Fin n, i ≠ j → ∃ σ : Fin n → Fin n,
      (∀ a, a ≠ i → a ≠ j → σ a ≠ a) ∧
      ∀ s ∈ Φ, (∃ x : Fin n → Bool,
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true) ≠ 0) →
        ∀ x : Fin n → Bool,
          (f (Function.update (Function.update x i false) j false) -
              s * f (Function.update (Function.update x i true) j true) ≠ 0 ↔
            ∀ a, a ≠ i → a ≠ j → x a = x (σ a))) :
    f (fun _ => false) ≠ 0 := by
  intro h0
  -- the all-zero string and the weight-two strings
  have upd0 : ∀ i j : Fin n,
      Function.update (Function.update (fun _ : Fin n => false) i false) j false = fun _ => false := by
    intro i j; funext k; simp [Function.update_apply]
  -- Claim A: every weight-two coefficient is nonzero, and every phase contraction is nonzero
  have claimA : ∀ i j : Fin n, i ≠ j →
      f (Function.update (Function.update (fun _ : Fin n => false) i true) j true) ≠ 0 := by
    intro i j hij
    obtain ⟨s, hs, x₀, hx₀⟩ := hnz i j hij
    obtain ⟨σ, -, hσ⟩ := hmatch i j hij
    have := (hσ s hs ⟨x₀, hx₀⟩ (fun _ => false)).mpr (fun _ _ _ => rfl)
    rw [upd0, h0, zero_sub] at this
    intro hz; apply this; rw [hz, mul_zero, neg_zero]
  have claimB : ∀ i j : Fin n, i ≠ j → ∀ s ∈ Φ, ∃ x : Fin n → Bool,
      f (Function.update (Function.update x i false) j false) -
        s * f (Function.update (Function.update x i true) j true) ≠ 0 := by
    intro i j hij s hs
    refine ⟨fun _ => false, ?_⟩
    rw [upd0, h0, zero_sub, neg_ne_zero]
    exact mul_ne_zero (hΦ0 s hs) (claimA i j hij)
  -- five distinct variables
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let p : Fin n := ⟨2, by omega⟩
  let q : Fin n := ⟨3, by omega⟩
  let r : Fin n := ⟨4, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  obtain ⟨σ, hσfix, hσ⟩ := hmatch i j hij
  -- for a partner t of p (t ∉ {i, j, p}), σ p = t
  have partner : ∀ t : Fin n, t ≠ i → t ≠ j → t ≠ p → σ p = t := by
    intro t hti htj htp
    have hpi : p ≠ i := by simp [p, i, Fin.ext_iff]
    have hpj : p ≠ j := by simp [p, j, Fin.ext_iff]
    set x := Function.update (Function.update (fun _ : Fin n => false) p true) t true with hx
    have ex0 : Function.update (Function.update x i false) j false = x := by
      funext k
      by_cases hkj : k = j
      · subst hkj
        rw [Function.update_self]
        symm
        rw [← Bool.not_eq_true, hx, e2_apply]
        rintro (h | h)
        · exact hpj h.symm
        · exact htj h.symm
      · by_cases hki : k = i
        · subst hki
          rw [Function.update_of_ne hkj, Function.update_self]
          symm
          rw [← Bool.not_eq_true, hx, e2_apply]
          rintro (h | h)
          · exact hpi h.symm
          · exact hti h.symm
        · rw [Function.update_of_ne hkj, Function.update_of_ne hki]
    have hpt := claimA p t (Ne.symm htp)
    have hne : ∃ s ∈ Φ, f (Function.update (Function.update x i false) j false) -
        s * f (Function.update (Function.update x i true) j true) ≠ 0 := by
      by_contra hc
      push Not at hc
      have e1 := hc s₁ h₁
      have e2 := hc s₂ h₂
      rw [ex0] at e1 e2
      have hF4 : (s₁ - s₂) * f (Function.update (Function.update x i true) j true) = 0 := by linear_combination e2 - e1
      have hF4' : f (Function.update (Function.update x i true) j true) = 0 := (mul_eq_zero.mp hF4).resolve_left (sub_ne_zero.mpr h₁₂)
      apply hpt
      have := e1
      rw [hF4', mul_zero, sub_zero] at this
      exact this
    obtain ⟨s, hs, hxs⟩ := hne
    have hcos := (hσ s hs (claimB i j hij s hs) x).mp hxs p hpi hpj
    have hxp : x p = true := (e2_apply p t p).mpr (Or.inl rfl)
    rw [hxp, eq_comm, hx, e2_apply] at hcos
    rcases hcos with h | h
    · exact absurd h (hσfix p hpi hpj)
    · exact h
  have h1 := partner q (by simp [q, i, Fin.ext_iff]) (by simp [q, j, Fin.ext_iff])
    (by simp [q, p, Fin.ext_iff])
  have h2 := partner r (by simp [r, i, Fin.ext_iff]) (by simp [r, j, Fin.ext_iff])
    (by simp [r, p, Fin.ext_iff])
  have : q = r := h1.symm.trans h2
  simp [q, r, Fin.ext_iff] at this

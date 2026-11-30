-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_22_xor_restriction_slices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:57:07.527127+00:00
-- url     : https://prove2.me/submissions/e06363e3-7858-43bd-a259-d8f939629599

import Mathlib

set_option autoImplicit false

theorem solution {n : ℕ} (F : (Fin n → Bool) → ℂ) (i j a b : Fin n) (ξ : Bool)
    (hab : a ≠ b) (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j)
    (S : Set ℂ) (s₁ s₂ : ℂ) (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hs : s₁ ≠ s₂)
    (hcc : ∀ (e : Bool) (s : ℂ), s ∈ S → ∀ y : Fin n → Bool,
      ((if ((Function.update (Function.update y a false) b e) i ^^
            (Function.update (Function.update y a false) b e) j) = ξ
          then F (Function.update (Function.update y a false) b e) else 0) +
        s * (if ((Function.update (Function.update y a true) b (!e)) i ^^
            (Function.update (Function.update y a true) b (!e)) j) = ξ
          then F (Function.update (Function.update y a true) b (!e)) else 0)) ≠ 0 →
      ((if ((Function.update (Function.update (fun k => !y k) a false) b e) i ^^
            (Function.update (Function.update (fun k => !y k) a false) b e) j) = ξ
          then F (Function.update (Function.update (fun k => !y k) a false) b e) else 0) +
        s * (if ((Function.update (Function.update (fun k => !y k) a true) b (!e)) i ^^
            (Function.update (Function.update (fun k => !y k) a true) b (!e)) j) = ξ
          then F (Function.update (Function.update (fun k => !y k) a true) b (!e)) else 0)) ≠ 0) :
    (∃ x : Fin n → Bool, x i = false ∧ x j = ξ ∧ F x ≠ 0) ↔
      (∃ x : Fin n → Bool, x i = true ∧ x j = !ξ ∧ F x ≠ 0) := by
  -- values of the overwritten strings at `i`, `j`
  have ui : ∀ (y : Fin n → Bool) (c d : Bool),
      Function.update (Function.update y a c) b d i = y i := by
    intro y c d; rw [Function.update_of_ne (Ne.symm hbi), Function.update_of_ne (Ne.symm hai)]
  have uj : ∀ (y : Fin n → Bool) (c d : Bool),
      Function.update (Function.update y a c) b d j = y j := by
    intro y c d; rw [Function.update_of_ne (Ne.symm hbj), Function.update_of_ne (Ne.symm haj)]
  -- every supported string of the restriction has a supported string with `i`, `j` flipped
  have flip : ∀ z : Fin n → Bool, (z i ^^ z j) = ξ → F z ≠ 0 →
      ∃ x : Fin n → Bool, x i = !z i ∧ x j = !z j ∧ F x ≠ 0 := by
    intro z hz hFz
    set e : Bool := z a ^^ z b with he
    -- `z` is one of the two lifts of its own residual string
    have hself : (Function.update (Function.update z a false) b e = z ∧ z a = false) ∨
        (Function.update (Function.update z a true) b (!e) = z ∧ z a = true) := by
      rcases hza : z a with _ | _
      · left
        refine ⟨?_, rfl⟩
        have : e = z b := by rw [he, hza]; simp
        rw [this, ← hza, Function.update_eq_self, Function.update_eq_self]
      · right
        refine ⟨?_, rfl⟩
        have : (!e) = z b := by rw [he, hza]; simp
        rw [this, ← hza, Function.update_eq_self, Function.update_eq_self]
    set A := (if ((Function.update (Function.update z a false) b e) i ^^
            (Function.update (Function.update z a false) b e) j) = ξ
          then F (Function.update (Function.update z a false) b e) else 0) with hA
    set B := (if ((Function.update (Function.update z a true) b (!e)) i ^^
            (Function.update (Function.update z a true) b (!e)) j) = ξ
          then F (Function.update (Function.update z a true) b (!e)) else 0) with hB
    have hAB : A ≠ 0 ∨ B ≠ 0 := by
      rcases hself with ⟨h1, _⟩ | ⟨h1, _⟩
      · left; rw [hA, h1, if_pos hz]; exact hFz
      · right; rw [hB, h1, if_pos hz]; exact hFz
    -- some phase avoids cancellation
    have hphase : ∃ s ∈ S, A + s * B ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have h1 := hcon s₁ hs₁
      have h2 := hcon s₂ hs₂
      have hB0 : B = 0 := by
        have : (s₁ - s₂) * B = 0 := by linear_combination h1 - h2
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (sub_eq_zero.mp h) hs
        · exact h
      have hA0 : A = 0 := by rw [hB0] at h1; simpa using h1
      rcases hAB with h | h
      · exact h hA0
      · exact h hB0
    obtain ⟨s, hsS, hne⟩ := hphase
    have hc := hcc e s hsS z hne
    -- a lift of the complementary residual string is supported
    by_cases h0 : (if ((Function.update (Function.update (fun k => !z k) a false) b e) i ^^
            (Function.update (Function.update (fun k => !z k) a false) b e) j) = ξ
          then F (Function.update (Function.update (fun k => !z k) a false) b e) else 0) = 0
    · rw [h0, zero_add] at hc
      have h1 := right_ne_zero_of_mul hc
      split_ifs at h1 with hx
      · exact ⟨_, ui _ _ _, uj _ _ _, h1⟩
      · exact absurd rfl h1
    · split_ifs at h0 with hx
      · exact ⟨_, ui _ _ _, uj _ _ _, h0⟩
      · exact absurd rfl h0
  constructor
  · rintro ⟨z, hzi, hzj, hFz⟩
    obtain ⟨x, hxi, hxj, hFx⟩ := flip z (by rw [hzi, hzj]; simp) hFz
    exact ⟨x, by rw [hxi, hzi]; rfl, by rw [hxj, hzj], hFx⟩
  · rintro ⟨z, hzi, hzj, hFz⟩
    obtain ⟨x, hxi, hxj, hFx⟩ := flip z (by rw [hzi, hzj]; cases ξ <;> rfl) hFz
    exact ⟨x, by rw [hxi, hzi]; rfl, by rw [hxj, hzj]; simp, hFx⟩

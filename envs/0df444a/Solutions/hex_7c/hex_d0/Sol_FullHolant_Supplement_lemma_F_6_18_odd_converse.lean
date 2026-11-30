-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_18_odd_converse
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:23:23.069127+00:00
-- url     : https://prove2.me/submissions/dee3e6d4-6f05-4fd6-9cba-6dc9d4bb8b65

import Mathlib

set_option autoImplicit false

theorem solution (N : ℕ) (hN : Odd N) (u v : Fin 4 → ℂ) (k l : Fin 4) (hkl : k ≠ l)
    (ρ δ γ : ℂ) (hδ : δ ^ N = 1) (hγ : γ ^ N = 1)
    (hk : u k = ρ ∧ v k = ρ * δ) (hzero : ∀ m, m ≠ k → m ≠ l → u m = 0 ∧ v m = 0)
    (hl : (u l = 0 ∧ v l = 0) ∨ (u l = ρ * (-γ) ∧ v l = ρ * (-(δ * γ⁻¹)))) :
    (∀ a b : Fin 4, a ≠ b → ∃ α : ℂ, α ^ N = 1 ∧
      ((u b = -α * u a ∧ v a = -α * v b) ∨ (v b = 0 ∧ u b = 0 ∧ v a = α * u a) ∨
        (u a = 0 ∧ v a = 0 ∧ u b = α * v b))) ∧
    (∀ i j : Fin 4, i ≠ j → ∃ α : ℂ, α ^ N = 1 ∧
      ((v i = -α * u j ∧ v j = -α * u i) ∨ (u i = 0 ∧ v i = 0 ∧ v j = α * u j) ∨
        (u j = 0 ∧ v j = 0 ∧ v i = α * u i))) := by
  have hN0 : N ≠ 0 := hN.pos.ne'
  have ne0 : ∀ α : ℂ, α ^ N = 1 → α ≠ 0 := by
    intro α hα h0; rw [h0, zero_pow hN0] at hα; exact zero_ne_one hα
  have hγ0 := ne0 γ hγ
  have hδ0 := ne0 δ hδ
  -- every pair has a μ_N ratio
  have ratio : ∀ a, ∃ r : ℂ, r ^ N = 1 ∧ v a = r * u a := by
    intro a
    by_cases hak : a = k
    · subst hak; exact ⟨δ, hδ, by rw [hk.1, hk.2]; ring⟩
    by_cases hal : a = l
    · subst hal
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨1, one_pow N, by rw [h1, h2]; ring⟩
      · refine ⟨δ * γ⁻¹ * γ⁻¹, by simp [mul_pow, inv_pow, hγ, hδ], ?_⟩
        rw [h1, h2]; field_simp
    · obtain ⟨h1, h2⟩ := hzero a hak hal
      exact ⟨1, one_pow N, by rw [h1, h2]; ring⟩
  -- relations in which one of the two pairs vanishes
  have diagP : ∀ a b : Fin 4, u b = 0 → v b = 0 → ∃ α : ℂ, α ^ N = 1 ∧
      ((u b = -α * u a ∧ v a = -α * v b) ∨ (v b = 0 ∧ u b = 0 ∧ v a = α * u a) ∨
        (u a = 0 ∧ v a = 0 ∧ u b = α * v b)) := by
    intro a b h1 h2
    obtain ⟨r, hr, e⟩ := ratio a
    exact ⟨r, hr, Or.inr (Or.inl ⟨h2, h1, e⟩)⟩
  have antiP : ∀ a b : Fin 4, u a = 0 → v a = 0 → ∃ α : ℂ, α ^ N = 1 ∧
      ((u b = -α * u a ∧ v a = -α * v b) ∨ (v b = 0 ∧ u b = 0 ∧ v a = α * u a) ∨
        (u a = 0 ∧ v a = 0 ∧ u b = α * v b)) := by
    intro a b h1 h2
    obtain ⟨r, hr, e⟩ := ratio b
    have hr0 := ne0 r hr
    refine ⟨r⁻¹, by rw [inv_pow, hr, inv_one], Or.inr (Or.inr ⟨h1, h2, ?_⟩)⟩
    rw [e]; field_simp
  have antiR : ∀ i j : Fin 4, u j = 0 → v j = 0 → ∃ α : ℂ, α ^ N = 1 ∧
      ((v i = -α * u j ∧ v j = -α * u i) ∨ (u i = 0 ∧ v i = 0 ∧ v j = α * u j) ∨
        (u j = 0 ∧ v j = 0 ∧ v i = α * u i)) := by
    intro i j h1 h2
    obtain ⟨r, hr, e⟩ := ratio i
    exact ⟨r, hr, Or.inr (Or.inr ⟨h1, h2, e⟩)⟩
  have diagR : ∀ i j : Fin 4, u i = 0 → v i = 0 → ∃ α : ℂ, α ^ N = 1 ∧
      ((v i = -α * u j ∧ v j = -α * u i) ∨ (u i = 0 ∧ v i = 0 ∧ v j = α * u j) ∨
        (u j = 0 ∧ v j = 0 ∧ v i = α * u i)) := by
    intro i j h1 h2
    obtain ⟨r, hr, e⟩ := ratio j
    exact ⟨r, hr, Or.inr (Or.inl ⟨h1, h2, e⟩)⟩
  have hγi : (γ⁻¹) ^ N = 1 := by rw [inv_pow, hγ, inv_one]
  have hdg : (δ * γ⁻¹) ^ N = 1 := by rw [mul_pow, hγi, hδ, one_mul]
  refine ⟨?_, ?_⟩
  · intro a b hab
    by_cases ha : a ≠ k ∧ a ≠ l
    · obtain ⟨h1, h2⟩ := hzero a ha.1 ha.2
      exact antiP a b h1 h2
    by_cases hb : b ≠ k ∧ b ≠ l
    · obtain ⟨h1, h2⟩ := hzero b hb.1 hb.2
      exact diagP a b h1 h2
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- one nonzero pair
      by_cases hbl : b = l
      · subst hbl; exact diagP a b h1 h2
      by_cases hal : a = l
      · subst hal; exact antiP a b h1 h2
      have : a = k := by by_contra h; exact ha ⟨h, hal⟩
      have : b = k := by by_contra h; exact hb ⟨h, hbl⟩
      exact absurd (by rw [‹a = k›, ‹b = k›]) hab
    · -- two nonzero pairs
      have hak : a = k ∨ a = l := by by_contra h; push Not at h; exact ha h
      have hbk : b = k ∨ b = l := by by_contra h; push Not at h; exact hb h
      rcases hak with rfl | rfl <;> rcases hbk with rfl | rfl
      · exact absurd rfl hab
      · refine ⟨γ, hγ, Or.inl ⟨?_, ?_⟩⟩
        · rw [h1, hk.1]; ring
        · rw [hk.2, h2]; field_simp
      · refine ⟨γ⁻¹, hγi, Or.inl ⟨?_, ?_⟩⟩
        · rw [h1, hk.1]; field_simp
        · rw [hk.2, h2]; field_simp
      · exact absurd rfl hab
  · intro i j hij
    by_cases hi : i ≠ k ∧ i ≠ l
    · obtain ⟨h1, h2⟩ := hzero i hi.1 hi.2
      exact diagR i j h1 h2
    by_cases hj : j ≠ k ∧ j ≠ l
    · obtain ⟨h1, h2⟩ := hzero j hj.1 hj.2
      exact antiR i j h1 h2
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hjl : j = l
      · subst hjl; exact antiR i j h1 h2
      by_cases hil : i = l
      · subst hil; exact diagR i j h1 h2
      have : i = k := by by_contra h; exact hi ⟨h, hil⟩
      have : j = k := by by_contra h; exact hj ⟨h, hjl⟩
      exact absurd (by rw [‹i = k›, ‹j = k›]) hij
    · have hik : i = k ∨ i = l := by by_contra h; push Not at h; exact hi h
      have hjk : j = k ∨ j = l := by by_contra h; push Not at h; exact hj h
      rcases hik with rfl | rfl <;> rcases hjk with rfl | rfl
      · exact absurd rfl hij
      · refine ⟨δ * γ⁻¹, hdg, Or.inl ⟨?_, ?_⟩⟩
        · rw [hk.2, h1]; field_simp
        · rw [h2, hk.1]; ring
      · refine ⟨δ * γ⁻¹, hdg, Or.inl ⟨?_, ?_⟩⟩
        · rw [h2, hk.1]; ring
        · rw [hk.2, h1]; field_simp
      · exact absurd rfl hij

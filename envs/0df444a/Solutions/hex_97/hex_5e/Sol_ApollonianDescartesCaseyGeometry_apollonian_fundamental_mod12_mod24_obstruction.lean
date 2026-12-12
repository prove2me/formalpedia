-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.apollonian_fundamental_mod12_mod24_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:13:54.913946+00:00
-- url     : https://prove2.me/submissions/f56f1c90-3b51-49cb-83b4-c295cb28fab0

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution (a b c d : Int) :
    (descartesQ2 a b c d = 0 → (a + b + c + d) % 2 = 0) ∧
    isApollonianFundState (-1) 2 2 3 ∧
    (isApollonianFundState a b c d →
      isApollonianFundState (2 * (b + c + d) - a) b c d ∧
      isApollonianFundState a (2 * (a + c + d) - b) c d ∧
      isApollonianFundState a b (2 * (a + b + d) - c) d ∧
      isApollonianFundState a b c (2 * (a + b + c) - d) ∧
      (a % 12 = 2 ∨ a % 12 = 3 ∨ a % 12 = 6 ∨ a % 12 = 11) ∧
      (b % 12 = 2 ∨ b % 12 = 3 ∨ b % 12 = 6 ∨ b % 12 = 11) ∧
      (c % 12 = 2 ∨ c % 12 = 3 ∨ c % 12 = 6 ∨ c % 12 = 11) ∧
      (d % 12 = 2 ∨ d % 12 = 3 ∨ d % 12 = 6 ∨ d % 12 = 11)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hq
    dsimp only [descartesQ2] at hq
    have hsq : (a + b + c + d) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by omega
    by_cases hev : (a + b + c + d) % 2 = 0
    · exact hev
    · have hodd : (a + b + c + d) % 2 = 1 := by omega
      have hrep : a + b + c + d = 2 * ((a + b + c + d) / 2) + 1 := by omega
      have hsq2 : (a + b + c + d) ^ 2 = 2 * (2 * ((a + b + c + d) / 2) ^ 2 + 2 * ((a + b + c + d) / 2)) + 1 := by
        rw [hrep]; grind
      omega
  · dsimp only [isApollonianFundState]; omega
  · intro hst
    have hstep4 : ∀ x y z w : Int,
        (x % 4 = 2 ∨ x % 4 = 3) ∧ (y % 4 = 2 ∨ y % 4 = 3) ∧ (z % 4 = 2 ∨ z % 4 = 3) ∧ (w % 4 = 2 ∨ w % 4 = 3) ∧
        x % 4 + y % 4 + z % 4 + w % 4 = 10 →
        ((2 * (y + z + w) - x) % 4 = 2 ∨ (2 * (y + z + w) - x) % 4 = 3) ∧
        (2 * (y + z + w) - x) % 4 + y % 4 + z % 4 + w % 4 = 10 := by
      intro x y z w h
      have hx : x % 4 = 2 ∨ x % 4 = 3 := h.1
      have hy : y % 4 = 2 ∨ y % 4 = 3 := h.2.1
      have hz : z % 4 = 2 ∨ z % 4 = 3 := h.2.2.1
      have hw : w % 4 = 2 ∨ w % 4 = 3 := h.2.2.2.1
      have hs : x % 4 + y % 4 + z % 4 + w % 4 = 10 := h.2.2.2.2
      omega
    have hstep3 : ∀ x y z w : Int,
        (x % 3 = 0 ∨ x % 3 = 2) ∧ (y % 3 = 0 ∨ y % 3 = 2) ∧ (z % 3 = 0 ∨ z % 3 = 2) ∧ (w % 3 = 0 ∨ w % 3 = 2) ∧
        (x % 3 + y % 3 + z % 3 + w % 3 = 4 ∨ x % 3 + y % 3 + z % 3 + w % 3 = 6) →
        ((2 * (y + z + w) - x) % 3 = 0 ∨ (2 * (y + z + w) - x) % 3 = 2) ∧
        ((2 * (y + z + w) - x) % 3 + y % 3 + z % 3 + w % 3 = 4 ∨
         (2 * (y + z + w) - x) % 3 + y % 3 + z % 3 + w % 3 = 6) := by
      intro x y z w h
      have hx : x % 3 = 0 ∨ x % 3 = 2 := h.1
      have hy : y % 3 = 0 ∨ y % 3 = 2 := h.2.1
      have hz : z % 3 = 0 ∨ z % 3 = 2 := h.2.2.1
      have hw : w % 3 = 0 ∨ w % 3 = 2 := h.2.2.2.1
      have hs : x % 3 + y % 3 + z % 3 + w % 3 = 4 ∨ x % 3 + y % 3 + z % 3 + w % 3 = 6 := h.2.2.2.2
      omega
    have hmod12 : ∀ x : Int, (x % 4 = 2 ∨ x % 4 = 3) → (x % 3 = 0 ∨ x % 3 = 2) →
        x % 12 = 2 ∨ x % 12 = 3 ∨ x % 12 = 6 ∨ x % 12 = 11 := by
      intro x h4 h3; omega
    have hperm_eq : ∀ p q r s K : Int, p + q + r + s = K → q + p + r + s = K ∧ r + p + q + s = K ∧ s + p + q + r = K := by
      intro p q r s K h; exact ⟨by omega, by omega, by omega⟩
    have hperm_or : ∀ p q r s : Int, (p + q + r + s = 4 ∨ p + q + r + s = 6) →
        (q + p + r + s = 4 ∨ q + p + r + s = 6) ∧
        (r + p + q + s = 4 ∨ r + p + q + s = 6) ∧
        (s + p + q + r = 4 ∨ s + p + q + r = 6) := by
      intro p q r s h; rcases h with h4 | h6
      · exact ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
      · exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
    dsimp only [isApollonianFundState] at hst ⊢
    rcases hst with ⟨ha4, hb4, hc4, hd4, hs4, ha3, hb3, hc3, hd3, hs3⟩
    have p4 := hperm_eq (a % 4) (b % 4) (c % 4) (d % 4) 10 hs4
    have p3 := hperm_or (a % 3) (b % 3) (c % 3) (d % 3) hs3
    have s1_4 := hstep4 a b c d ⟨ha4, hb4, hc4, hd4, hs4⟩
    have s1_3 := hstep3 a b c d ⟨ha3, hb3, hc3, hd3, hs3⟩
    have s2_4 := hstep4 b a c d ⟨hb4, ha4, hc4, hd4, p4.1⟩
    have s2_3 := hstep3 b a c d ⟨hb3, ha3, hc3, hd3, p3.1⟩
    have s3_4 := hstep4 c a b d ⟨hc4, ha4, hb4, hd4, p4.2.1⟩
    have s3_3 := hstep3 c a b d ⟨hc3, ha3, hb3, hd3, p3.2.1⟩
    have s4_4 := hstep4 d a b c ⟨hd4, ha4, hb4, hc4, p4.2.2⟩
    have s4_3 := hstep3 d a b c ⟨hd3, ha3, hb3, hc3, p3.2.2⟩
    refine ⟨⟨s1_4.1, hb4, hc4, hd4, s1_4.2, s1_3.1, hb3, hc3, hd3, s1_3.2⟩,
            ⟨ha4, s2_4.1, hc4, hd4, (hperm_eq _ _ _ _ 10 s2_4.2).1, ha3, s2_3.1, hc3, hd3, (hperm_or _ _ _ _ s2_3.2).1⟩,
            ⟨ha4, hb4, s3_4.1, hd4, (hperm_eq _ _ _ _ 10 (hperm_eq _ _ _ _ 10 s3_4.2).2.1).2.1, ha3, hb3, s3_3.1, hd3, (hperm_or _ _ _ _ (hperm_or _ _ _ _ s3_3.2).2.1).2.1⟩,
            ⟨ha4, hb4, hc4, s4_4.1, (hperm_eq _ _ _ _ 10 (hperm_eq _ _ _ _ 10 (hperm_eq _ _ _ _ 10 s4_4.2).2.2).2.2).2.2, ha3, hb3, hc3, s4_3.1, (hperm_or _ _ _ _ (hperm_or _ _ _ _ (hperm_or _ _ _ _ s4_3.2).2.2).2.2).2.2⟩,
            hmod12 a ha4 ha3, hmod12 b hb4 hb3, hmod12 c hc4 hc3, hmod12 d hd4 hd3⟩

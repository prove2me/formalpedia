-- Prove2me | solution 1 for ColourApproxDecode.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:14:09.4048+00:00
-- url     : https://prove2.me/submissions/cadbde0c-c5ad-4f80-b6ad-9faa80113f67

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false

open ColourApproxDecode

private lemma emod_sub_one_of_dvd {K K' : ℤ} (hK' : 0 < K') (hd : K' ∣ K) :
    (K - 1) % K' = K' - 1 := by
  obtain ⟨c, rfl⟩ := hd
  have h : K' * c - 1 = (K' - 1) + K' * (c - 1) := by ring
  rw [h, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem solution (ℓ M : ℕ) (hM : IsPow2 M) (n n' : ℕ) (hnn' : n ≤ n') (hn' : n' + 1 ≤ ℓ)
    (A B : ℤ) (hA : 0 ≤ A ∧ A < 2 ^ (ℓ - 1)) (hB : 0 ≤ B ∧ B < 2 ^ (ℓ - 1))
    (hP : IsPortalTile ℓ M n A B) : IsPortalTile ℓ M n' A B := by
  obtain ⟨m, rfl⟩ := hM
  unfold IsPortalTile at hP ⊢
  have hee : ℓ - 1 - n' ≤ ℓ - 1 - n := by omega
  generalize ℓ - 1 - n = e at hP hee
  generalize ℓ - 1 - n' = e' at hee ⊢
  push_cast at hP ⊢
  have hdvd : (2:ℤ) ^ e' ∣ 2 ^ e := pow_dvd_pow 2 hee
  have hK'pos : (0:ℤ) < 2 ^ e' := by positivity
  have h0 : ∀ x : ℤ, x % 2 ^ e = 0 → x % 2 ^ e' = 0 := by
    intro x hx
    rw [← Int.emod_emod_of_dvd x hdvd, hx, Int.zero_emod]
  have h1 : ∀ x : ℤ, x % 2 ^ e = 2 ^ e - 1 → x % 2 ^ e' = 2 ^ e' - 1 := by
    intro x hx
    rw [← Int.emod_emod_of_dvd x hdvd, hx]
    exact emod_sub_one_of_dvd hK'pos hdvd
  have hb : ∀ x : ℤ, (x % 2 ^ e = 0 ∨ x % 2 ^ e = 2 ^ e - 1) →
      (x % 2 ^ e' = 0 ∨ x % 2 ^ e' = 2 ^ e' - 1) := by
    rintro x (hx | hx)
    · exact Or.inl (h0 x hx)
    · exact Or.inr (h1 x hx)
  have hdiv : ∀ x : ℤ, ¬ ((2:ℤ) ^ e' ≤ 2 ^ m) → ((2:ℤ) ^ e / 2 ^ m) ∣ x % 2 ^ e →
      ((2:ℤ) ^ e' / 2 ^ m) ∣ x % 2 ^ e' := by
    intro x hlt hx
    have hm : m ≤ e' := by
      by_contra h
      push Not at h
      exact hlt (pow_le_pow_right₀ (by norm_num) h.le)
    have hpos : (2:ℤ) ^ m ≠ 0 := by positivity
    have hK' : (2:ℤ) ^ e' = 2 ^ m * 2 ^ (e' - m) := by
      rw [← pow_add]; congr 1; omega
    have hK : (2:ℤ) ^ e = 2 ^ m * 2 ^ (e - m) := by
      rw [← pow_add]; congr 1; omega
    have hq' : (2:ℤ) ^ e' / 2 ^ m = 2 ^ (e' - m) := by
      rw [hK', Int.mul_ediv_cancel_left _ hpos]
    have hq : (2:ℤ) ^ e / 2 ^ m = 2 ^ (e - m) := by
      rw [hK, Int.mul_ediv_cancel_left _ hpos]
    rw [hq'] 
    rw [hq] at hx
    have hd1 : (2:ℤ) ^ (e' - m) ∣ 2 ^ (e - m) := pow_dvd_pow 2 (by omega)
    have hd2 : (2:ℤ) ^ (e' - m) ∣ 2 ^ e' := pow_dvd_pow 2 (by omega)
    rw [← Int.emod_emod_of_dvd x hdvd, Int.emod_def]
    exact dvd_sub (hd1.trans hx) (dvd_mul_of_dvd_left hd2 _)
  obtain ⟨hbd, hcase⟩ := hP
  refine ⟨?_, ?_⟩
  · rcases hbd with h | h | h | h
    · exact Or.inl (h0 A h)
    · exact Or.inr (Or.inl (h1 A h))
    · exact Or.inr (Or.inr (Or.inl (h0 B h)))
    · exact Or.inr (Or.inr (Or.inr (h1 B h)))
  · by_cases hKM : (2:ℤ) ^ e' ≤ 2 ^ m
    · exact Or.inl hKM
    · rcases hcase with hle | ⟨ha, hb'⟩ | ⟨ha, hd⟩ | ⟨hb', hd⟩
      · exact Or.inl ((pow_le_pow_right₀ (by norm_num) hee).trans hle)
      · exact Or.inr (Or.inl ⟨hb A ha, hb B hb'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hb A ha, hdiv B hKM hd⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hb B hb', hdiv A hKM hd⟩))

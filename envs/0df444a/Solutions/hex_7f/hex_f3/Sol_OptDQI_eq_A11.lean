-- Prove2me | solution 1 for OptDQI.eq_A11
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T12:25:19.355479+00:00
-- url     : https://prove2.me/submissions/6afc31e8-abb5-48d9-b79a-805fdda0eaf1

import Mathlib
import Definitions.hex_c7.hex_f4.Def_OptDQI_XP

namespace OptDQI

lemma a11_nat (s j : ℕ) (hs : 1 ≤ s) : 2 * (s + j) < s * 2 ^ (j + 2) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have : s * 2 ^ (j + 2) = 4 * (s * 2 ^ j) := by ring
  rw [this]; nlinarith

lemma a11_term (k s : ℕ) (hk : 1 ≤ k) :
    overlapTableA9 k s < 1 / 2 + (s : ℝ) / (2 * k) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold overlapTableA9
  split_ifs with h0 h1 h2
  · subst h0; simp
  · subst h1; have : (0 : ℝ) < (1 : ℕ) / (2 * k) := by positivity
    simpa using this
  · obtain ⟨j, rfl⟩ : ∃ j, k = s + j := ⟨k - s, by omega⟩
    rw [show s + j - s + 2 = j + 2 by omega]
    have hn := a11_nat s j (by omega)
    have hr : (2 * ((s : ℝ) + j)) < (s : ℝ) * 2 ^ (j + 2) := by exact_mod_cast hn
    have hp : (0 : ℝ) < 2 ^ (j + 2) := by positivity
    have : 1 / (2 : ℝ) ^ (j + 2) < (s : ℝ) / (2 * ((s + j : ℕ) : ℝ)) := by
      rw [div_lt_div_iff₀ hp (by push_cast; positivity)]; push_cast; linarith
    linarith
  · have hsk : (k : ℝ) < s := by exact_mod_cast (by omega : k < s)
    have : (1 : ℝ) / 2 < (s : ℝ) / (2 * k) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith

theorem a11_main (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (R : ℝ)
    (s : Fin m → ℕ) (hB : (((∑ i, s i : ℕ)) : ℝ) ≤ (2 * k : ℝ) * R * m) :
    ∑ i, overlapTableA9 k (s i) < (1 / 2 + R) * m := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  calc ∑ i, overlapTableA9 k (s i) < ∑ i, (1 / 2 + (s i : ℝ) / (2 * k)) :=
        Finset.sum_lt_sum_of_nonempty hne fun i _ => a11_term k (s i) hk
    _ = m / 2 + ((∑ i, s i : ℕ) : ℝ) / (2 * k) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div]; push_cast; simp [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ (1 / 2 + R) * m := by
        have : ((∑ i, s i : ℕ) : ℝ) / (2 * k) ≤ R * m := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith

end OptDQI

theorem solution (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (R : ℝ) (_hR0 : 0 < R) (_hR1 : R < 1)
    (s : Fin m → ℕ) (_hs : ∀ i, s i ≤ 2 * k)
    (hB : (((∑ i, s i : ℕ)) : ℝ) ≤ (2 * k : ℝ) * R * m) :
    ∑ i, OptDQI.overlapTableA9 k (s i) < (1 / 2 + R) * m :=
  OptDQI.a11_main k m hk hm R s hB

-- Prove2me | solution 1 for ElliottHalberstam.farey_spaced
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:10:28.50983+00:00
-- url     : https://prove2.me/submissions/dea870d6-bb30-4fa5-8897-35728ac1ec4b

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

section
open Finset

namespace ElliottHalberstam

theorem mem_fareyIndex {Q : ℕ} {p : Σ _ : ℕ, ℕ} :
    p ∈ fareyIndex Q ↔ (1 ≤ p.1 ∧ p.1 ≤ Q) ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1 := by
  simp [fareyIndex, mem_sigma, mem_filter]

section zmod

variable {q : ℕ} [NeZero q]

end zmod

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
theorem solution {Q : ℕ} : ∀ p ∈ fareyIndex Q, ∀ p' ∈ fareyIndex Q, p ≠ p' →
    1 / (Q : ℝ) ^ 2 ≤ distInt (fareyPoint p - fareyPoint p') := by
  rintro ⟨q, b⟩ hp ⟨q', b'⟩ hp' hne
  rw [mem_fareyIndex] at hp hp'
  obtain ⟨⟨hq1, hqQ⟩, hbq, hcop⟩ := hp
  obtain ⟨⟨hq1', hqQ'⟩, hbq', hcop'⟩ := hp'
  simp only at hq1 hqQ hbq hcop hq1' hqQ' hbq' hcop'
  simp only [fareyPoint]
  set x : ℝ := -(b : ℝ) / q - -(b' : ℝ) / q' with hx
  set z : ℤ := round x with hz
  set m : ℤ := (b' : ℤ) * q - b * q' - z * q * q' with hm
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le hq0 (by exact_mod_cast hqQ)
  have hm0 : m ≠ 0 := by
    intro h0
    have hqpos : (0 : ℤ) < q := by exact_mod_cast hq1
    -- `q' ∣ q`
    have h1 : (q' : ℤ) ∣ (q : ℤ) * b' := ⟨b + z * q, by rw [hm] at h0; linarith⟩
    have c1 : IsCoprime (q' : ℤ) (b' : ℤ) := (Nat.isCoprime_iff_coprime.2 hcop').symm
    have d1 : q' ∣ q := Int.natCast_dvd_natCast.1 (c1.dvd_of_dvd_mul_right h1)
    -- `q ∣ q'`
    have h2 : (q : ℤ) ∣ (q' : ℤ) * b := ⟨b' - z * q', by rw [hm] at h0; linarith⟩
    have c2 : IsCoprime (q : ℤ) (b : ℤ) := (Nat.isCoprime_iff_coprime.2 hcop).symm
    have d2 : q ∣ q' := Int.natCast_dvd_natCast.1 (c2.dvd_of_dvd_mul_right h2)
    have hqq : q = q' := Nat.dvd_antisymm d2 d1
    subst hqq
    have h3 : (q : ℤ) ∣ (b' : ℤ) - b := ⟨z, by rw [hm] at h0; nlinarith⟩
    have h4 : |(b' : ℤ) - b| < q := by rw [abs_lt]; constructor <;> omega
    have h5 := Int.eq_zero_of_abs_lt_dvd h3 h4
    exact hne (by congr 1; omega)
  have hxz : x - z = (m : ℝ) / ((q : ℝ) * q') := by
    rw [hx, hm]; push_cast; field_simp; ring
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have := Int.one_le_abs hm0
    exact_mod_cast this
  rw [distInt, hxz, abs_div, abs_of_pos (mul_pos hq0 hq0')]
  have hqq' : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have h1 : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have h2 : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
    nlinarith
  calc 1 / (Q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * q') :=
        one_div_le_one_div_of_le (mul_pos hq0 hq0') hqq'
    _ ≤ |(m : ℝ)| / ((q : ℝ) * q') := by gcongr

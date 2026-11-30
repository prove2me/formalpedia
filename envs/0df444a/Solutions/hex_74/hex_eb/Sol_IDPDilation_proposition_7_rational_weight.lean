-- Prove2me | solution 1 for IDPDilation.proposition_7_rational_weight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:48:47.100507+00:00
-- url     : https://prove2.me/submissions/3e02a7d2-1607-4013-b9c1-9cb94cae1b9f

import Mathlib

theorem solution {m : ℕ} (zA zB : Fin m → ℤ) (hne : zA ≠ zB) (lam : ℝ)
    (h0 : 0 < lam) (h1 : lam < 1)
    (hint : ∀ i, ∃ t : ℤ, lam * (zA i : ℝ) + (1 - lam) * (zB i : ℝ) = t) :
    ∃ p k : ℕ, Nat.Coprime p k ∧ 0 < p ∧ p < k ∧ lam = ((k - p : ℕ) : ℝ) / k ∧
      ∀ i, (k : ℤ) ∣ zB i - zA i := by
  -- λ (zA i - zB i) is an integer for every i
  have hint' : ∀ i, ∃ s : ℤ, lam * ((zA i - zB i : ℤ) : ℝ) = s := by
    intro i
    obtain ⟨t, ht⟩ := hint i
    refine ⟨t - zB i, ?_⟩
    push_cast
    linarith
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hd : (zA i₀ - zB i₀ : ℤ) ≠ 0 := sub_ne_zero.mpr hi₀
  obtain ⟨s, hs⟩ := hint' i₀
  have hdr : ((zA i₀ - zB i₀ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hd
  set q : ℚ := (s : ℚ) / ((zA i₀ - zB i₀ : ℤ) : ℚ) with hq
  have hlq : lam = (q : ℝ) := by
    rw [hq]; push_cast
    rw [eq_div_iff (by exact_mod_cast hd)]
    push_cast at hs ⊢
    linarith
  have hq0 : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := hlq ▸ h0
    exact_mod_cast this
  have hq1 : q < 1 := by
    have : (q : ℝ) < 1 := hlq ▸ h1
    exact_mod_cast this
  set n : ℕ := q.num.natAbs with hn
  have hnum : (n : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_lt (Rat.num_pos.mpr hq0))
  have hnpos : 0 < n := by
    have := Rat.num_pos.mpr hq0
    omega
  have hqnd : (q : ℝ) = (n : ℝ) / (q.den : ℝ) := by
    have hnr : ((q.num : ℤ) : ℝ) = (n : ℝ) := by rw [← hnum]; simp
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast
    rw [hnr]
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hnlt : n < q.den := by
    have : (n : ℝ) / (q.den : ℝ) < 1 := hqnd ▸ (by exact_mod_cast hq1)
    rw [div_lt_one hden] at this
    exact_mod_cast this
  have hcop : Nat.Coprime n q.den := q.reduced
  refine ⟨q.den - n, q.den, ?_, by omega, by omega, ?_, ?_⟩
  · exact (Nat.coprime_self_sub_left hnlt.le).mpr hcop
  · rw [Nat.sub_sub_self hnlt.le, hlq, hqnd]
  · intro i
    obtain ⟨si, hsi⟩ := hint' i
    -- n * (zA i - zB i) = si * den
    have hreal : (n : ℝ) * ((zA i - zB i : ℤ) : ℝ) = (si : ℝ) * (q.den : ℝ) := by
      rw [hlq, hqnd] at hsi
      field_simp at hsi
      linarith
    have hintg : (n : ℤ) * (zA i - zB i) = si * (q.den : ℤ) := by exact_mod_cast hreal
    have hdvd : (q.den : ℤ) ∣ (n : ℤ) * (zA i - zB i) := ⟨si, by rw [hintg]; ring⟩
    have hg : Int.gcd (q.den : ℤ) (n : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hcop.symm
    have := Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hg
    have h2 : zB i - zA i = -(zA i - zB i) := by ring
    rw [h2]
    exact (dvd_neg).mpr this

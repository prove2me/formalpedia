-- Prove2me | solution 1 for GlobalTheory.QuadGenerator.half_coords
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:43:48.746859+00:00
-- url     : https://prove2.me/submissions/843e9179-f1d4-473a-86a5-f8039914a7c0

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {d : ℕ} (hd : d.Prime) {a b : ℚ} (hx : IsIntegral ℤ ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt d : ℝ)))) : ∃ t k n : ℤ, (t : ℚ) = 2 * a ∧ (k : ℚ) = 2 * b ∧ t ^ 2 + d * k ^ 2 = 4 * n := by
  set x : ℂ := (a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt d : ℝ)) with hxdef
  have hsq : ((Real.sqrt d : ℝ) : ℂ) ^ 2 = (d : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; simp
  have hz : (Complex.I * (Real.sqrt d : ℝ)) ^ 2 = -(d : ℂ) := by
    rw [mul_pow, hsq, Complex.I_sq]; ring
  have hcx : (starRingEnd ℂ) x = (a : ℂ) - (b : ℂ) * (Complex.I * (Real.sqrt d : ℝ)) := by
    rw [hxdef]; simp [Complex.conj_ofReal]; try ring
  have hcint : IsIntegral ℤ ((starRingEnd ℂ) x) := hx.map (starRingEnd ℂ).toIntAlgHom
  have ratint : ∀ r : ℚ, IsIntegral ℤ ((r : ℂ)) → ∃ m : ℤ, (m : ℚ) = r := by
    intro r hr
    have h1 : IsIntegral ℤ r := by
      refine (isIntegral_algHom_iff ((algebraMap ℚ ℂ).toIntAlgHom) (algebraMap ℚ ℂ).injective (x := r)).1 ?_
      simpa using hr
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
    exact ⟨m, by simpa using hm⟩
  obtain ⟨t, ht⟩ := ratint (2 * a) (by
    have h := hx.add hcint
    rw [hcx, hxdef] at h
    have e : (((2 * a : ℚ)) : ℂ) = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt d : ℝ))) + ((a : ℂ) - (b : ℂ) * (Complex.I * (Real.sqrt d : ℝ))) := by
      push_cast; ring
    rw [e]; exact h)
  obtain ⟨n, hn⟩ := ratint (a ^ 2 + d * b ^ 2) (by
    have h := hx.mul hcint
    rw [hcx, hxdef] at h
    have e : (((a ^ 2 + d * b ^ 2 : ℚ)) : ℂ) = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt d : ℝ))) * ((a : ℂ) - (b : ℂ) * (Complex.I * (Real.sqrt d : ℝ))) := by
      have : ((a : ℂ) + b * (Complex.I * (Real.sqrt d : ℝ))) * ((a : ℂ) - b * (Complex.I * (Real.sqrt d : ℝ))) = a ^ 2 - b ^ 2 * (Complex.I * (Real.sqrt d : ℝ)) ^ 2 := by ring
      rw [this, hz]; push_cast; ring
    rw [e]; exact h)
  obtain ⟨m, hm⟩ := ratint (-(d * (2 * b) ^ 2)) (by
    have h := (hx.sub hcint).pow 2
    rw [hcx, hxdef] at h
    have e : (((-(d * (2 * b) ^ 2) : ℚ)) : ℂ) = (((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt d : ℝ))) - ((a : ℂ) - (b : ℂ) * (Complex.I * (Real.sqrt d : ℝ)))) ^ 2 := by
      have : ((a : ℂ) + b * (Complex.I * (Real.sqrt d : ℝ)) - ((a : ℂ) - b * (Complex.I * (Real.sqrt d : ℝ)))) ^ 2 = 4 * b ^ 2 * (Complex.I * (Real.sqrt d : ℝ)) ^ 2 := by ring
      rw [this, hz]; push_cast; ring
    rw [e]; exact h)
  -- k integer
  have hk : ∃ k : ℤ, (k : ℚ) = 2 * b := by
    set k : ℚ := 2 * b with hkdef
    have hden : k.den = 1 := by
      have h1 : (d : ℚ) * k ^ 2 = -m := by linarith
      have h2 : (d : ℚ) * (k.num : ℚ) ^ 2 = -m * (k.den : ℚ) ^ 2 := by
        have : (k : ℚ) = k.num / k.den := (Rat.num_div_den k).symm
        have hd0 : (k.den : ℚ) ≠ 0 := by exact_mod_cast k.den_nz
        rw [this] at h1
        field_simp at h1
        linarith
      have h3 : (d : ℤ) * k.num ^ 2 = -m * (k.den : ℤ) ^ 2 := by exact_mod_cast h2
      have hcop : IsCoprime ((k.den : ℤ)) (k.num) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        have := k.reduced
        rw [Int.gcd_comm]; simpa [Int.gcd, Int.natAbs] using this
      have h4 : ((k.den : ℤ) ^ 2) ∣ (d : ℤ) * k.num ^ 2 := ⟨-m, by rw [h3]; ring⟩
      have h5 : ((k.den : ℤ) ^ 2) ∣ (d : ℤ) := (hcop.pow.dvd_of_dvd_mul_right h4)
      have h6 : k.den ^ 2 ∣ d := by exact_mod_cast h5
      have h7 := (Nat.dvd_prime hd).1 (dvd_trans (Dvd.intro_left _ (sq k.den).symm) h6)
      rcases h7 with h7 | h7
      · exact h7
      · exfalso
        have hdd : k.den ^ 2 ∣ k.den := by rw [h7] at h6 ⊢; exact h6
        have hp := hd.two_le
        have : k.den ^ 2 ≤ k.den := Nat.le_of_dvd k.den_pos hdd
        nlinarith
    exact ⟨k.num, by exact (Rat.den_eq_one_iff k).1 hden⟩
  obtain ⟨k, hk⟩ := hk
  refine ⟨t, k, n, ht, hk, ?_⟩
  have : ((t : ℚ) ^ 2 + d * k ^ 2) = 4 * n := by
    rw [ht, hk, hn]; ring
  exact_mod_cast this

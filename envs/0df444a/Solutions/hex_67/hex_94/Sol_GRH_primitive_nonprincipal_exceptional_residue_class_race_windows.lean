-- Prove2me | solution 1 for GRH.primitive_nonprincipal_exceptional_residue_class_race_windows
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:55:13.100721+00:00
-- url     : https://prove2.me/submissions/beda607a-1adf-4380-a632-c623a4a258f7

import Theorems.hex_ba.hex_6d.Thm_GRH_primitive_nonprincipal_prime_only_fourth_power_ramp_windows
import Theorems.hex_9d.hex_8f.Thm_GRH_nonprincipal_complex_ramp_bound_above_five_eighths
import Theorems.hex_92.hex_2c.Thm_GRH_prime_only_corrected_ramp_sqrt_error
import Theorems.hex_c9.hex_ff.Thm_GRH_finite_signed_prime_prefix_average_equals_ramp_difference
import Theorems.hex_3a.hex_8f.Thm_TowardsGRH_LW56e2_b83dbbd_dirichlet_zero_free_bound
import Mathlib

open Finset ArithmeticFunction

private lemma projected_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1)
    (S : Finset ℕ) (v : ℕ → ℝ) (t : ℝ) :
    (∑ p ∈ S, v p * (χ (p : ZMod q)).re) =
      ∑ a : ZMod q, (χ a).re * ((∑ p ∈ S, if a = (p : ZMod q) then v p else 0) - t) := by
  classical
  have hz : (∑ a : ZMod q, (χ a).re) = 0 := by
    simpa only [Complex.re_sum, Complex.zero_re] using
      congrArg Complex.re (MulChar.sum_eq_zero_of_ne_one hn)
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ←sum_mul, hz, zero_mul, sub_zero]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp [mul_comm]

theorem solution :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ θ : ℝ, 1/2 < θ → θ < (0.8749570698 : ℝ) →
        (θ ≤ 5/8 ∨ ∃ z : ℂ, χ.LFunction z = 0 ∧ θ < z.re) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧
          ∀ j : ℕ, K ≤ j → (j-1)^4 ≤ ⌊((K^4 : ℕ):ℝ)^(1+δ)⌋₊+1 →
          let k := j^4
          let w := fun p : ℕ => Real.log p*((k:ℝ)/(max k p:ℕ)-(k:ℝ)/(k^4:ℕ))
          let U := ∑ p ∈ range (k^4+1) with p.Prime, if IsUnit (p:ZMod q) then w p else 0;
          -(C*(k:ℝ)^θ) ≤ ∑ a : ZMod q, (χ a).re *
            ((∑ p ∈ range (k^4+1) with p.Prime, if a = (p:ZMod q) then w p else 0) -
            U/(q.totient:ℝ)) := by
  classical
  intro q _ χ hp hn θ hθ hθr _
  let r : ℝ := 0.8749570698
  have noZeroAbove (z : ℂ) (hz : χ.LFunction z = 0) : z.re ≤ r := by
    by_contra! h
    exact (TowardsGRH_LW56e2_b83dbbd.dirichlet_zero_free_bound χ h
      (fun hPole => hn hPole.1)) hz
  obtain ⟨A, hA, rampAbs⟩ :=
    GRH.nonprincipal_complex_ramp_bound_above_five_eighths χ hn r
      (by norm_num [r]) (by norm_num [r]) noZeroAbove
  obtain ⟨E, hE, primePower⟩ := GRH.prime_only_corrected_ramp_sqrt_error
  obtain ⟨δ, C, hδ, hC, windows⟩ :=
    GRH.primitive_nonprincipal_prime_only_fourth_power_ramp_windows q χ hp hn θ hθ hθr.le
  let B := A + E
  have hB : 0 ≤ B := add_nonneg hA hE
  let b : ℕ → ℝ := fun n => (χ (n : ZMod q)).re
  have hb (n : ℕ) : |b n| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  let L := deriv χ.LFunction 1 / χ.LFunction 1
  let d := L.re + ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n) * b n / n
  let f : ℕ → ℝ := fun n => (if n.Prime then Real.log n else 0) * b n
  let P (m : ℕ) :=
    (∑ n ∈ range (m + 1) with n.Prime, Real.log n * b n *
      max ((m : ℝ) / (n : ℝ) - 1) 0) + (m : ℝ) * d
  let F (m : ℕ) :=
    (∑ n ∈ range (m + 1), vonMangoldt n * b n *
      max ((m : ℝ) / (n : ℝ) - 1) 0) + (m : ℝ) * L.re
  have ramp_difference (m : ℕ) (hm : 1 ≤ m) : |F m - P m| ≤ E * Real.sqrt m := by
    have h := (primePower b hb).2 m hm L.re
    have primes :
        (∑ n ∈ range (m + 1) with n.Prime, vonMangoldt n * b n *
          max ((m : ℝ)/(n : ℝ)-1) 0) =
        (∑ n ∈ range (m + 1) with n.Prime, Real.log n * b n *
          max ((m : ℝ)/(n : ℝ)-1) 0) := by
      apply sum_congr rfl
      intro n hn
      rw [vonMangoldt_apply_prime (mem_filter.mp hn).2]
    rw [primes] at h
    exact h
  have prime_ramp_abs (m : ℕ) (hm : 2 ≤ m) : |P m| ≤ B * (m : ℝ) ^ r := by
    let Z :=
      (∑ n ∈ range (m + 1), (vonMangoldt n : ℂ) * χ (n : ZMod q) *
        (max ((m : ℝ) / (n : ℝ) - 1) 0 : ℝ)) + (m : ℂ) * L
    have hZ := rampAbs (m : ℝ) (by exact_mod_cast (show 1 < m by omega))
    simp only [Nat.floor_natCast, Complex.ofReal_natCast] at hZ
    change ‖Z‖ ≤ A * (m : ℝ) ^ r at hZ
    have hF : Z.re = F m := by
      simp only [Z, F, b, Complex.add_re, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
        Complex.natCast_re, Complex.natCast_im]
    have hFR : |F m| ≤ A * (m : ℝ) ^ r := by
      rw [← hF]
      exact (Complex.abs_re_le_norm _).trans hZ
    have err := ramp_difference m (by omega)
    have hmReal : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hroot : Real.sqrt (m : ℝ) ≤ (m : ℝ) ^ r := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hmReal (by norm_num [r])
    calc
      |P m| = |F m - (F m - P m)| := by ring_nf
      _ ≤ |F m| + |F m - P m| := abs_sub _ _
      _ ≤ A * (m : ℝ)^r + E * (m : ℝ)^r :=
        add_le_add hFR (err.trans (mul_le_mul_of_nonneg_left hroot hE))
      _ = B * (m : ℝ)^r := by rw [show B = A + E from rfl, add_mul]
  have htail (k : ℕ) (hk : 2 ≤ k) :
      |(k : ℝ) / ((k^4 : ℕ) : ℝ) * P (k^4)| ≤ B * (k : ℝ) ^ θ := by
    have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hkPos : 0 < (k : ℝ) := by positivity
    have hM : k ≤ k^4 := Nat.le_self_pow (by decide) k
    have hscale : 0 ≤ (k : ℝ) / ((k^4 : ℕ) : ℝ) := by positivity
    have h4 : ((k^4 : ℕ) : ℝ)^r = (k : ℝ) ^ (4 * r) := by
      rw [Nat.cast_pow, show (k : ℝ) ^ (4 : ℕ) = (k : ℝ) ^ (4 : ℝ) by
        exact (Real.rpow_natCast (k : ℝ) 4).symm, ← Real.rpow_mul hkPos.le]
    have h3 : (k : ℝ) ^ (3 : ℝ) = (k : ℝ) ^ (3 : ℕ) := by
      exact Real.rpow_natCast (k : ℝ) 3
    calc
      |(k : ℝ) / ((k^4 : ℕ) : ℝ) * P (k^4)|
          ≤ (k : ℝ) / ((k^4 : ℕ) : ℝ) * (B * ((k^4 : ℕ) : ℝ)^r) := by
        rw [abs_mul, abs_of_nonneg hscale]
        exact mul_le_mul_of_nonneg_left (prime_ramp_abs (k^4) (hk.trans hM)) hscale
      _ = B * (k : ℝ) ^ (4*r - 3) := by
        rw [h4, Nat.cast_pow, Real.rpow_sub hkPos, h3]
        field_simp
      _ ≤ B * (k : ℝ) ^ θ := by
        apply mul_le_mul_of_nonneg_left _ hB
        exact Real.rpow_le_rpow_of_exponent_le hk1
          ((show 4*r - 3 ≤ 1/2 by norm_num [r]).trans hθ.le)
  refine ⟨δ, C + B, hδ, add_nonneg hC hB, ?_⟩
  intro K₀
  obtain ⟨K, hK, hK₁, window⟩ := windows (max K₀ 2)
  refine ⟨K, (le_max_left _ _).trans hK, hK₁, ?_⟩
  intro j hj hpad
  let k := j^4
  let M := k^4
  let S := (range (M+1)).filter Nat.Prime
  let w := fun p : ℕ => Real.log p*((k:ℝ)/(max k p:ℕ)-(k:ℝ)/M)
  have hk : 2 ≤ k := ((le_max_right K₀ 2).trans (hK.trans hj)).trans
    (Nat.le_self_pow (by decide) j)
  have hM : k ≤ M := Nat.le_self_pow (by decide) _
  have upper : P k ≤ C * (k : ℝ) ^ θ := window j hj hpad
  have tailLower := (abs_le.mp (htail k hk)).1
  let V := (k : ℝ) * ∑ n ∈ Ico k M, (∑ i ∈ range (n + 1), f i) /
    ((n : ℝ) * ((n : ℝ) + 1))
  have hf : f 0 = 0 := by simp [f]
  have finite := GRH.finite_signed_prime_prefix_average_equals_ramp_difference f hf d k M
    (by omega) hM
  have ramp_format (m : ℕ) :
      (∑ i ∈ range (m + 1), f i * max ((m : ℝ) / i - 1) 0) + (m : ℝ) * d = P m := by
    dsimp only [P]
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases hi : i.Prime <;> simp [f, hi]
  have difference : P k + V = (k : ℝ) / M * P M := by
    simpa only [V, ramp_format] using finite.2
  have weighted : V = ∑ p ∈ S, w p * b p := by
    refine finite.1.trans ?_
    rw [show S = (range (M+1)).filter Nat.Prime from rfl, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i.Prime
    · simp only [f, w, hi, if_true]
      ring
    · simp [f, hi]
  let t := (∑ p ∈ S, if IsUnit (p : ZMod q) then w p else 0) / (q.totient : ℝ)
  change -((C + B) * (k : ℝ)^θ) ≤
    ∑ a : ZMod q, (χ a).re * ((∑ p ∈ S, if a = (p : ZMod q) then w p else 0) - t)
  rw [← projected_mass χ hn S w t, ← weighted]
  change -(B * (k : ℝ)^θ) ≤ (k : ℝ) / M * P M at tailLower
  linarith

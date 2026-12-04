-- Prove2me | solution 1 for KikuchiMoore.Moore.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T10:30:42.083008+00:00
-- url     : https://prove2.me/submissions/57cd79d0-8d56-4b89-b614-1ff4803f8d23

import Definitions.hex_4a.hex_9e.Def_KikuchiMoore_Moore_Core

open scoped BigOperators
open Real

namespace KMLemma32

lemma pow_succ_le_exp (m : ℕ) : ((m:ℝ)+1)^m ≤ exp 1 * (m:ℝ)^m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have h1 : (m:ℝ)+1 = m * (1 + 1/m) := by field_simp
    rw [h1, mul_pow, mul_comm]
    gcongr
    calc (1+1/(m:ℝ))^m ≤ (exp (1/m))^m := by
          gcongr; linarith [add_one_le_exp (1/(m:ℝ))]
      _ = exp 1 := by rw [← exp_nat_mul]; field_simp

lemma pow_self_pos (m : ℕ) : (0:ℝ) < (m:ℝ)^m := by
  rcases m with _ | m
  · simp
  · positivity

lemma a_mono : Monotone (fun m : ℕ => (m.factorial:ℝ) * exp m / (m:ℝ)^m) := by
  apply monotone_nat_of_le_succ
  intro m
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [div_le_div_iff₀ (pow_self_pos m) (by positivity)]
  have h := pow_succ_le_exp m
  have hA : (0:ℝ) ≤ (m.factorial:ℝ) * exp m * ((m:ℝ)+1) := by positivity
  calc (m.factorial:ℝ) * exp m * ((m:ℝ)+1)^(m+1)
      = ((m.factorial:ℝ) * exp m * ((m:ℝ)+1)) * ((m:ℝ)+1)^m := by ring
    _ ≤ ((m.factorial:ℝ) * exp m * ((m:ℝ)+1)) * (exp 1 * (m:ℝ)^m) :=
        mul_le_mul_of_nonneg_left h hA
    _ = ((m:ℝ)+1) * (m.factorial:ℝ) * exp ((m:ℝ)+1) * (m:ℝ)^m := by
        rw [exp_add]; ring

lemma two_pow_le (m q : ℕ) (hm : 0 < m) (hqm : q ≤ m) :
    (2:ℝ)^q * (m:ℝ)^m ≤ ((m:ℝ)+q)^m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp1 : (0:ℝ) ≤ (q:ℝ)/m := by positivity
  have hp2 : (q:ℝ)/m ≤ 1 := by
    rw [div_le_one hm']; exact_mod_cast hqm
  have hb : (2:ℝ)^((q:ℝ)/m) ≤ 1 + (q:ℝ)/m := by
    have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) hp1 hp2
    norm_num at this; linarith
  have h2 : (2:ℝ)^q = ((2:ℝ)^((q:ℝ)/m))^m := by
    rw [← Real.rpow_natCast ((2:ℝ)^((q:ℝ)/m)) m, ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ hm'.ne', Real.rpow_natCast]
  have h3 : ((m:ℝ)+q)^m = (1 + (q:ℝ)/m)^m * (m:ℝ)^m := by
    rw [← mul_pow]; congr 1; field_simp
  rw [h2, h3]
  gcongr

lemma desc_bound (l q : ℕ) (hq : 1 ≤ q) (hql : 2*q ≤ l) :
    (2/exp 1)^q * (l:ℝ)^q ≤ (l.descFactorial q : ℝ) := by
  set m := l - q with hmdef
  have hlm : l = m + q := by omega
  have hm : 0 < m := by omega
  have hqm : q ≤ m := by omega
  have hmono := a_mono (show m ≤ l by omega)
  simp only at hmono
  have hfac : (l.factorial : ℝ) = (m.factorial:ℝ) * (l.descFactorial q : ℝ) := by
    rw [hmdef]; exact_mod_cast (Nat.factorial_mul_descFactorial (by omega : q ≤ l)).symm
  rw [hfac, div_le_div_iff₀ (pow_self_pos m) (pow_self_pos l)] at hmono
  have hmf : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hexp : exp (l:ℝ) = exp (m:ℝ) * exp 1 ^ q := by
    rw [hlm, Nat.cast_add, exp_add, ← exp_nat_mul, mul_one]
  rw [hexp] at hmono
  -- hmono : m! * e^m * l^l ≤ m! * D * (e^m * e^q) * m^m
  have key : (l:ℝ)^l ≤ (l.descFactorial q : ℝ) * exp 1 ^ q * (m:ℝ)^m := by
    have hem : 0 < (m.factorial:ℝ) * exp (m:ℝ) := by positivity
    have : ((m.factorial:ℝ) * exp (m:ℝ)) * (l:ℝ)^l ≤
        ((m.factorial:ℝ) * exp (m:ℝ)) * ((l.descFactorial q : ℝ) * exp 1 ^ q * (m:ℝ)^m) := by
      linarith
    exact le_of_mul_le_mul_left this hem
  have h2 := two_pow_le m q hm hqm
  have hl : (l:ℝ) = m + q := by exact_mod_cast hlm
  have hll : (l:ℝ)^l = (l:ℝ)^q * ((m:ℝ)+q)^m := by
    calc (l:ℝ)^l = (l:ℝ)^(m+q) := by rw [← hlm]
      _ = _ := by rw [pow_add, hl]; ring
  rw [hll] at key
  have hlq : (0:ℝ) ≤ (l:ℝ)^q := by positivity
  have h4 : (2:ℝ)^q * (l:ℝ)^q * (m:ℝ)^m ≤ (l.descFactorial q : ℝ) * exp 1 ^ q * (m:ℝ)^m := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hlq]
  have h5 := le_of_mul_le_mul_right h4 (pow_self_pos m)
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

lemma choose_id (n l q : ℕ) (hql : q ≤ l) (hln : l + q ≤ n) :
    (n-2*q).choose (l-q) * n.descFactorial (2*q) =
      n.choose l * (l.descFactorial q * (n-l).descFactorial q) := by
  have hpos : 0 < (l-q).factorial * (n-l-q).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have e1 : n - 2*q - (l-q) = n - l - q := by omega
  have hA : (n-2*q).choose (l-q) * (l-q).factorial * (n-l-q).factorial = (n-2*q).factorial := by
    rw [← e1]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hB : (n - 2*q).factorial * n.descFactorial (2*q) = n.factorial :=
    Nat.factorial_mul_descFactorial (by omega)
  have hC : n.choose l * l.factorial * (n-l).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hD : (l-q).factorial * l.descFactorial q = l.factorial :=
    Nat.factorial_mul_descFactorial hql
  have hE : (n-l-q).factorial * (n-l).descFactorial q = (n-l).factorial :=
    Nat.factorial_mul_descFactorial (by omega)
  calc (n-2*q).choose (l-q) * n.descFactorial (2*q) * ((l-q).factorial * (n-l-q).factorial)
      = ((n-2*q).choose (l-q) * (l-q).factorial * (n-l-q).factorial) * n.descFactorial (2*q) := by
        ring
    _ = n.factorial := by rw [hA, hB]
    _ = n.choose l * ((l-q).factorial * l.descFactorial q) *
          ((n-l-q).factorial * (n-l).descFactorial q) := by rw [hD, hE, hC]
    _ = _ := by ring

end KMLemma32

open KMLemma32 in
theorem solution {n k l q : ℕ} (hk : 3 ≤ k) (hc : KikuchiMoore.Moore.Central n k l)
    (hq : 1 ≤ q) (hqk : q ≤ k) :
    (9/10 : ℝ) * (2 / Real.exp 1)^q * ((l : ℝ)/n)^q ≤
      (Nat.choose (n-2*q) (l-q) : ℝ) / Nat.choose n l := by
  obtain ⟨h1, h2⟩ := hc
  have hql : 2*q ≤ l := by omega
  have hqkl : q * l ≤ k * l := Nat.mul_le_mul_right l hqk
  have hn : 100 * q * l ≤ n := by nlinarith
  have hl2n : 2 * l ≤ n := by nlinarith
  have hnpos : 0 < n := by nlinarith
  have hid := choose_id n l q (by omega) (by omega)
  have hid' : ((n-2*q).choose (l-q) : ℝ) * (n.descFactorial (2*q) : ℝ) =
      (n.choose l : ℝ) * ((l.descFactorial q : ℝ) * ((n-l).descFactorial q : ℝ)) := by
    exact_mod_cast hid
  have hCpos : (0:ℝ) < n.choose l := by exact_mod_cast Nat.choose_pos (by omega)
  have hNpos : (0:ℝ) < n.descFactorial (2*q) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hratio : ((n-2*q).choose (l-q) : ℝ) / n.choose l =
      ((l.descFactorial q : ℝ) * ((n-l).descFactorial q : ℝ)) / n.descFactorial (2*q) := by
    rw [div_eq_div_iff hCpos.ne' hNpos.ne']; linarith
  rw [hratio, le_div_iff₀ hNpos]
  have hn' : (0:ℝ) < n := by exact_mod_cast hnpos
  -- bounds
  have hN : (n.descFactorial (2*q) : ℝ) ≤ (n:ℝ)^(2*q) := by
    exact_mod_cast Nat.descFactorial_le_pow n (2*q)
  have hDl := desc_bound l q hq hql
  have hDn : ((n:ℝ) - 2*l)^q ≤ ((n-l).descFactorial q : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (n-l) q
    have h' : (n - 2*l)^q ≤ (n-l).descFactorial q :=
      le_trans (Nat.pow_le_pow_left (by omega) q) h
    have hc : ((n - 2*l : ℕ) : ℝ) = (n:ℝ) - 2*l := by
      rw [Nat.cast_sub hl2n]; push_cast; ring
    rw [← hc]; exact_mod_cast h'
  have hB : (9/10:ℝ) ≤ (((n:ℝ) - 2*l)/n)^q := by
    have hb := one_add_mul_le_pow (a := -(2*(l:ℝ)/n)) (by
      have : 2*(l:ℝ)/n ≤ 1 := by
        rw [div_le_one hn']; exact_mod_cast hl2n
      linarith) q
    have he : 1 + -(2*(l:ℝ)/n) = ((n:ℝ) - 2*l)/n := by field_simp; ring
    rw [he] at hb
    have hlq : (q:ℝ) * (2*(l:ℝ)/n) ≤ 1/10 := by
      rw [← mul_div_assoc, div_le_iff₀ hn']
      have : (100 * q * l : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    nlinarith
  have hpos1 : (0:ℝ) ≤ (2/exp 1)^q * (l:ℝ)^q := by positivity
  have hpos2 : (0:ℝ) ≤ ((n:ℝ) - 2*l) := by
    have : (2*l : ℝ) ≤ n := by exact_mod_cast hl2n
    linarith
  calc (9/10:ℝ) * (2/exp 1)^q * ((l:ℝ)/n)^q * (n.descFactorial (2*q) : ℝ)
      ≤ (9/10:ℝ) * (2/exp 1)^q * ((l:ℝ)/n)^q * (n:ℝ)^(2*q) := by gcongr
    _ = (9/10:ℝ) * ((2/exp 1)^q * (l:ℝ)^q) * (n:ℝ)^q := by
        simp only [div_pow, two_mul, pow_add]; field_simp
    _ ≤ (((n:ℝ) - 2*l)/n)^q * ((2/exp 1)^q * (l:ℝ)^q) * (n:ℝ)^q := by gcongr
    _ = ((2/exp 1)^q * (l:ℝ)^q) * ((n:ℝ) - 2*l)^q := by
        rw [div_pow]; field_simp
    _ ≤ (l.descFactorial q : ℝ) * ((n-l).descFactorial q : ℝ) := by
        gcongr

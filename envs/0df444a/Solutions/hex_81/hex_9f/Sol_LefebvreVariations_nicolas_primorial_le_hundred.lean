-- Prove2me | solution 1 for LefebvreVariations.nicolas_primorial_le_hundred
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T14:14:38.973247+00:00
-- url     : https://prove2.me/submissions/dc06911d-5ae2-4080-bf50-ab87e5666fbf

import Mathlib

lemma nicolas_totient_primorial (n : ℕ) :
    (primorial n).totient = ∏ q ∈ n.primesLE, (q - 1) := by
  have h := Nat.totient_mul_prod_primeFactors (primorial n)
  rw [primeFactors_primorial, ← primorial_eq_prod_primesLE] at h
  have hpos := primorial_pos n
  rw [mul_comm (primorial n)] at h
  exact Nat.eq_of_mul_eq_mul_right hpos h

lemma nicolas_log_twenty : (2.99 : ℝ) < Real.log 20 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 2.99 ^ 100 = Real.exp 1 ^ 299 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 299 < (2.7182818286 : ℝ) ^ 299 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have h3 : (2.7182818286 : ℝ) ^ 299 ≤ 20 ^ 100 := by
    rw [show (299 : ℕ) = 13 * 23 by norm_num, pow_mul]; norm_num
  exact lt_of_pow_lt_pow_left₀ 100 (by norm_num) (by linarith)

lemma nicolas_gamma_lt : Real.eulerMascheroniConstant < 0.61 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 20
  have hH : (harmonic 20 : ℝ) = 55835135 / 15519504 := by
    rw [show (55835135 / 15519504 : ℝ) = ((55835135 / 15519504 : ℚ) : ℝ) by norm_num]
    congr 1
    simp [harmonic, Finset.sum_range_succ]
    norm_num
  simp only [Real.eulerMascheroniSeq', show (20 : ℕ) ≠ 0 by norm_num, if_false, hH] at h
  have := nicolas_log_twenty
  push_cast at h
  linarith

lemma nicolas_exp_gamma_lt : Real.exp Real.eulerMascheroniConstant < 1.8405 := by
  refine lt_trans (Real.exp_lt_exp.mpr nicolas_gamma_lt) ?_
  have h1 : Real.exp 0.61 ^ 100 = Real.exp 1 ^ 61 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 61 < (2.7182818286 : ℝ) ^ 61 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have h3 : (2.7182818286 : ℝ) ^ 61 ≤ 1.8405 ^ 100 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 100 (by norm_num) (by linarith)

lemma nicolas_exp_nat_ge (m : ℕ) : (2.7182818283 : ℝ) ^ m ≤ Real.exp m := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le m

lemma nicolas_case (p N M k a b : ℕ) (hN : primorial p = N)
    (hM : ∏ q ∈ p.primesLE, (q - 1) = M) (hb : 0 < b) (hN2 : (2 : ℝ) ≤ N) (hk1 : 1 ≤ k)
    (hk : (N : ℝ) ≤ 2.7182818283 ^ k) (hab : (k : ℝ) ^ b ≤ 2.7182818283 ^ a)
    (hfin : (1.8405 : ℝ) * ((a : ℝ) / b) < (N : ℝ) / M) :
    let n := primorial p
    (n : ℝ) / n.totient > Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n) := by
  intro n
  have hn : n = N := hN
  have ht : n.totient = M := by rw [show n = primorial p from rfl, nicolas_totient_primorial, hM]
  rw [ht, hn]
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have h1 : Real.log N ≤ k := by
    rw [Real.log_le_iff_le_exp (by linarith)]
    exact hk.trans (nicolas_exp_nat_ge k)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have h2 : Real.log (Real.log N) ≤ Real.log k := Real.log_le_log hlogN h1
  have h3 : Real.log k ≤ (a : ℝ) / b := by
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    rw [le_div_iff₀ hbR, mul_comm, ← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact hab.trans (nicolas_exp_nat_ge a)
  have hab0 : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
  have he := nicolas_exp_gamma_lt
  have hepos := Real.exp_pos Real.eulerMascheroniConstant
  show _ < _
  calc Real.exp Real.eulerMascheroniConstant * Real.log (Real.log N)
      ≤ Real.exp Real.eulerMascheroniConstant * ((a : ℝ) / b) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) hepos.le
    _ ≤ 1.8405 * ((a : ℝ) / b) := mul_le_mul_of_nonneg_right he.le hab0
    _ < (N : ℝ) / M := hfin

theorem solution :
    ∀ p : ℕ, p.Prime → p ≤ 100 →
      let n := primorial p
      (n : ℝ) / n.totient > Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n) := by
  intro p hp hp100
  interval_cases p <;> norm_num at hp
  · exact nicolas_case 2 2 1 1 0 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 3 6 2 2 7 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 5 30 8 4 14 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 7 210 48 6 18 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 11 2310 480 8 21 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 13 30030 5760 11 24 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 17 510510 92160 14 27 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 19 9699690 1658880 17 29 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 23 223092870 36495360 20 30 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 29 6469693230 1021870080 23 32 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 31 200560490130 30656102400 27 33 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 37 7420738134810 1103619686400 30 35 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 41 304250263527210 44144787456000 34 36 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 43 13082761331670030 1854081073152000 38 37 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 47 614889782588491410 85287729364992000 41 38 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 53 32589158477190044730 4434961926979584000 45 39 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 59 1922760350154212639070 257227791764815872000 50 40 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 61 117288381359406970983270 15433667505888952320000 54 40 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 67 7858321551080267055879090 1018622055388670853120000 58 41 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 71 557940830126698960967415390 71303543877206959718400000 62 42 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 73 40729680599249024150621323470 5133855159158901099724800000 66 42 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 79 3217644767340672907899084554130 400440702414394285778534400000 71 43 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 83 267064515689275851355624017992790 32836137597980331433839820800000 75 44 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 89 23768741896345550770650537601358310 2889580108622269166177904230400000 80 44 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nicolas_case 97 2305567963945518424753102147331756070 277399690427737839953078806118400000 84 45 10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

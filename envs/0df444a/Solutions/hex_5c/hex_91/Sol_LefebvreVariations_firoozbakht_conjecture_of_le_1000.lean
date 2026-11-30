-- Prove2me | solution 1 for LefebvreVariations.firoozbakht_conjecture_of_le_1000
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T23:28:05.011301+00:00
-- url     : https://prove2.me/submissions/45bfbb8c-2b87-4b5f-829a-8f36c49fe321

import Mathlib

def SP : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

def isPB (n : ℕ) : Bool := decide (2 ≤ n) && SP.all (fun q => decide (n < q * q) || n % q != 0 || n == q)

def naive (m : ℕ) : Bool := decide (2 ≤ m) && (List.range' 2 (m - 2)).all (fun d => m % d != 0)

lemma naive_complete (m : ℕ) (h : m.Prime) : naive m = true := by
  simp only [naive, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq]
  refine ⟨h.two_le, fun d hd hmod => ?_⟩
  exact (Nat.prime_def_lt'.mp h).2 d hd.1 (by omega) (Nat.dvd_of_mod_eq_zero hmod)

lemma SP_check : (List.range 97).all (fun m => !naive m || SP.contains m) = true := by decide +kernel

lemma SP_complete (m : ℕ) (hm : m < 97) (h : m.Prime) : m ∈ SP := by
  have := List.all_eq_true.mp SP_check m (List.mem_range.mpr hm)
  simp [naive_complete m h] at this
  exact this

lemma SP_prime : ∀ q ∈ SP, q.Prime := by decide

lemma isPB_sound (n : ℕ) (hn : n < 9409) (h : isPB n = true) : n.Prime := by
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at h
  by_contra hnp
  have h1 : n ≠ 1 := by omega
  set m := n.minFac
  have hmp : m.Prime := Nat.minFac_prime h1
  have hsq : m * m ≤ n := by have := Nat.minFac_sq_le_self (by omega) hnp; simpa [sq] using this
  have hm97 : m < 97 := by nlinarith
  rcases h.2 m (SP_complete m hm97 hmp) with (h3 | h3) | h3
  · omega
  · exact h3 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · exact hnp (h3 ▸ hmp)

lemma isPB_complete (n : ℕ) (h : n.Prime) : isPB n = true := by
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨h.two_le, fun q hq => ?_⟩
  by_cases hd : n % q = 0
  · right; exact ((Nat.prime_dvd_prime_iff_eq (SP_prime q hq) h).mp (Nat.dvd_of_mod_eq_zero hd)).symm
  · left; right; exact hd

lemma isPB_iff (n : ℕ) (hn : n < 9409) : isPB n = true ↔ n.Prime :=
  ⟨isPB_sound n hn, isPB_complete n⟩

def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933]

lemma P_len : P.length = 1002 := by decide +kernel
def chain2 (R : ℕ → ℕ → Bool) : List ℕ → Bool
  | a :: b :: rest => R a b && chain2 R (b :: rest)
  | _ => true

lemma chain2_spec (R : ℕ → ℕ → Bool) : ∀ (l : List ℕ), chain2 R l = true → ∀ i, i + 1 < l.length →
    R (l.getD i 0) (l.getD (i + 1) 0) = true := by
  intro l
  induction l with
  | nil => intro _ i hi; simp at hi
  | cons a t ih =>
    intro h i hi
    match t, h, ih, hi with
    | [], _, _, hi => simp at hi
    | b :: rest, h, ih, hi =>
      simp only [chain2, Bool.and_eq_true] at h
      rcases i with _ | i
      · simpa using h.1
      · have := ih h.2 i (by simp at hi ⊢; omega)
        simpa using this

lemma P_all : P.all (fun p => isPB p && decide (p < 9409)) = true := by decide +kernel

lemma P_ok (i : ℕ) (hi : i < 1002) : isPB (P.getD i 0) = true ∧ P.getD i 0 < 9409 := by
  have hm : P.getD i 0 ∈ P := by
    rw [List.getD_eq_getElem _ _ (by rw [P_len]; exact hi)]; exact List.getElem_mem _
  have := List.all_eq_true.mp P_all _ hm
  simpa using this

def stepR (a b : ℕ) : Bool :=
  decide (a < b) && (Nat.count (fun k => isPB (a + k) = true) (b - a) == 1)

lemma P_chain : chain2 stepR P = true := by decide +kernel

lemma P_mono (i : ℕ) (hi : i < 1001) : P.getD i 0 < P.getD (i + 1) 0 := by
  have := chain2_spec stepR P P_chain i (by rw [P_len]; omega)
  simp only [stepR, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

lemma P_stepB (i : ℕ) (hi : i < 1001) :
    Nat.count (fun k => isPB (P.getD i 0 + k) = true) (P.getD (i + 1) 0 - P.getD i 0) = 1 := by
  have := chain2_spec stepR P P_chain i (by rw [P_len]; omega)
  simp only [stepR, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this.2

lemma count_congr_B (a g : ℕ) (h : a + g ≤ 9409) :
    Nat.count (fun k => Nat.Prime (a + k)) g = Nat.count (fun k => isPB (a + k) = true) g := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [Finset.mem_range] at hk
  exact (isPB_iff (a + k) (by omega)).symm

lemma P_count : ∀ i, i < 1002 → Nat.count Nat.Prime (P.getD i 0) = i := by
  intro i
  induction i with
  | zero => intro _; decide
  | succ i ih =>
    intro hi
    have hm := P_mono i (by omega)
    have := Nat.count_add Nat.Prime (P.getD i 0) (P.getD (i + 1) 0 - P.getD i 0)
    rw [Nat.add_sub_cancel' hm.le, ih (by omega),
      count_congr_B _ _ (by have := (P_ok (i + 1) (by omega)).2; omega), P_stepB i (by omega)] at this
    exact this

lemma nth_P (i : ℕ) (hi : i < 1002) : Nat.nth Nat.Prime i = P.getD i 0 := by
  have := Nat.nth_count (isPB_sound _ (P_ok i hi).2 (P_ok i hi).1)
  rwa [P_count i hi] at this

def firo : ℕ → List ℕ → Bool
  | n, a :: b :: rest => decide (b ^ (n + 1) < a ^ (n + 2)) && firo (n + 1) (b :: rest)
  | _, _ => true

lemma firo_spec : ∀ (l : List ℕ) (n0 : ℕ), firo n0 l = true → ∀ i, i + 1 < l.length →
    (l.getD (i + 1) 0) ^ (n0 + i + 1) < (l.getD i 0) ^ (n0 + i + 2) := by
  intro l
  induction l with
  | nil => intro _ _ i hi; simp at hi
  | cons a t ih =>
    intro n0 h i hi
    match t, h, ih, hi with
    | [], _, _, hi => simp at hi
    | b :: rest, h, ih, hi =>
      simp only [firo, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases i with _ | i
      · simpa using h.1
      · have := ih (n0 + 1) h.2 i (by simp at hi ⊢; omega)
        simp only [List.getD_cons_succ]
        rw [show n0 + (i + 1) + 1 = n0 + 1 + i + 1 by ring, show n0 + (i + 1) + 2 = n0 + 1 + i + 2 by ring]
        exact this

lemma firo_ok : firo 0 P = true := by decide +kernel

lemma real_step (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) (h : b ^ (n + 1) < a ^ (n + 2)) :
    b ^ ((n + 2 : ℝ)⁻¹) < a ^ ((n + 1 : ℝ)⁻¹) := by
  by_contra hc
  push_neg at hc
  set N := (n + 1) * (n + 2)
  have hpow := pow_le_pow_left₀ (by positivity) hc N
  have e1 : (a ^ ((n + 1 : ℝ)⁻¹)) ^ N = a ^ (n + 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_natCast a (n + 2)]
    congr 1; simp only [N]; push_cast; field_simp
  have e2 : (b ^ ((n + 2 : ℝ)⁻¹)) ^ N = b ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← Real.rpow_natCast b (n + 1)]
    congr 1; simp only [N]; push_cast; field_simp
  rw [e1, e2] at hpow
  linarith

theorem solution (n : ℕ) (hn : n ≤ 1000) :
    (Nat.nth Nat.Prime (n + 1) : ℝ) ^ ((n + 2 : ℝ)⁻¹) <
    (Nat.nth Nat.Prime n : ℝ) ^ ((n + 1 : ℝ)⁻¹) := by
  rw [nth_P n (by omega), nth_P (n + 1) (by omega)]
  have hi := firo_spec P 0 firo_ok n (by rw [P_len]; omega)
  rw [Nat.zero_add] at hi
  have ha : 0 < P.getD n 0 := (isPB_sound _ (P_ok n (by omega)).2 (P_ok n (by omega)).1).pos
  have hb : 0 < P.getD (n + 1) 0 := (isPB_sound _ (P_ok (n+1) (by omega)).2 (P_ok (n+1) (by omega)).1).pos
  apply real_step _ _ (by exact_mod_cast ha) (by exact_mod_cast hb) n
  exact_mod_cast hi

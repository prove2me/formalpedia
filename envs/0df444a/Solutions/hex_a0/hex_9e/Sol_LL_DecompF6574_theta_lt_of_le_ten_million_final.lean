-- Prove2me | solution 1 for LL_DecompF6574.theta_lt_of_le_ten_million_final
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-15T00:38:39.64224+00:00
-- url     : https://prove2.me/submissions/1eed133e-a71f-4a80-915b-a2fd36060592

import Mathlib

open Real

namespace TH
def DS : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191]
def SD1 : List ℕ := List.replicate 16 0
def SD2 : List ℕ := List.replicate 16 0
def SD3 : List ℕ := List.replicate 16 0
def SD4 : List ℕ := List.replicate 16 0
def SD5 : List ℕ := List.replicate 16 0
def SD6 : List ℕ := List.replicate 16 0
def SD7 : List ℕ := List.replicate 16 0
def SD8 : List ℕ := List.replicate 16 0
def SD9 : List ℕ := List.replicate 16 0
def SD10 : List ℕ := List.replicate 9 0
end TH

namespace TH

def sq {β : Sort _} (a : ℕ) (k : ℕ → β) : β :=
  match a with
  | 0 => k 0
  | m + 1 => k (m + 1)

lemma sq_eq {β : Sort _} (a : ℕ) (k : ℕ → β) : sq a k = k a := by
  cases a <;> rfl

def W : ℕ := 2 ^ 16
def KK : ℕ := 2 ^ 40
def C2 : ℕ := 762123385050
def H : ℕ := 100000
def G : ℕ := 1000

def lgF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => cond (Nat.blt m 2) 0 (lgF f (m / 2) + 1)

def rep (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => rep d k ||| (rep d k <<< (d * 2 ^ k))

def mask (a d : ℕ) : ℕ :=
  ((rep d (lgF 30 (W / d) + 2)) <<< (max (d * ((a + d - 1) / d)) (2 * d) - a)) % 2 ^ W

def segX (a : ℕ) : ℕ := (2 ^ W - 1) ^^^ DS.foldl (fun acc d => acc ||| mask a d) 0

attribute [irreducible] segX

def okc (n Bt B : ℕ) : Bool := Nat.blt n H || Nat.blt 10000000 n || Nat.blt ((Bt + B) * C2) (n * KK)

def fac (m g : ℕ) : ℕ := cond (Nat.beq g 0) 1 m
def mk (g : ℕ) : ℕ := (2 ^ g - 1) / 2

def grpG (e Bt n P Bj x g1 g2 g3 g4 g5 g6 g7 g8 dB : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  sq (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8) fun o8 =>
  sq (Bj + dB) fun Bj' =>
  sq (P * (fac (n + g1) g1 * fac (n + g1 + g2) g2 * fac (n + g1 + g2 + g3) g3 * fac (n + g1 + g2 + g3 + g4) g4 *
        fac (n + g1 + g2 + g3 + g4 + g5) g5 * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 *
        fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + o8) g8)) fun P' =>
  (Nat.beq (x &&& (mk g1 ||| (mk g2 <<< g1) ||| (mk g3 <<< (g1 + g2)) ||| (mk g4 <<< (g1 + g2 + g3))
      ||| (mk g5 <<< (g1 + g2 + g3 + g4)) ||| (mk g6 <<< (g1 + g2 + g3 + g4 + g5))
      ||| (mk g7 <<< (g1 + g2 + g3 + g4 + g5 + g6)) ||| (mk g8 <<< (g1 + g2 + g3 + g4 + g5 + g6 + g7)))) 0
    && Nat.ble o8 G && Nat.ble (n + o8) e && Nat.beq (P' >>> Bj') 0 && okc n Bt Bj',
   n + o8, P', Bj', x >>> o8)

def stp (P a k : ℕ) : ℕ := cond (Nat.beq (P >>> (a + 2 ^ k)) 0) a (a + 2 ^ k)

def blg (P0 : ℕ) : ℕ :=
  sq P0 fun P =>
  sq (stp P 0 17) fun a =>
  sq (stp P a 16) fun a =>
  sq (stp P a 15) fun a =>
  sq (stp P a 14) fun a =>
  sq (stp P a 13) fun a =>
  sq (stp P a 12) fun a =>
  sq (stp P a 11) fun a =>
  sq (stp P a 10) fun a =>
  sq (stp P a 9) fun a =>
  sq (stp P a 8) fun a =>
  sq (stp P a 7) fun a =>
  sq (stp P a 6) fun a =>
  sq (stp P a 5) fun a =>
  sq (stp P a 4) fun a =>
  sq (stp P a 3) fun a =>
  sq (stp P a 2) fun a =>
  sq (stp P a 1) fun a =>
  sq (stp P a 0) fun a =>
  a

def gp (x : ℕ) : ℕ := cond (Nat.beq x 0) 0 (blg (x ^^^ (x - 1)) + 1)

def inner (e Bt : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | 0, n, _, Bj, _ => (false, n, Bj)
  | f + 1, n, P, Bj, x =>
    cond (Nat.beq x 0)
      (cond (Nat.ble (e - n) G && Nat.ble n e && Nat.beq (P >>> Bj) 0 && okc n Bt Bj)
        (true, e, Bj) (false, n, Bj))
      (sq (gp x) fun g1 => sq (gp (x >>> g1)) fun g2 => sq (gp (x >>> (g1 + g2))) fun g3 =>
       sq (gp (x >>> (g1 + g2 + g3))) fun g4 => sq (gp (x >>> (g1 + g2 + g3 + g4))) fun g5 =>
       sq (gp (x >>> (g1 + g2 + g3 + g4 + g5))) fun g6 =>
       sq (gp (x >>> (g1 + g2 + g3 + g4 + g5 + g6))) fun g7 =>
       sq (gp (x >>> (g1 + g2 + g3 + g4 + g5 + g6 + g7))) fun g8 =>
       sq (blg (P * (fac (n + g1) g1 * fac (n + g1 + g2) g2 * fac (n + g1 + g2 + g3) g3 * fac (n + g1 + g2 + g3 + g4) g4 *
        fac (n + g1 + g2 + g3 + g4 + g5) g5 * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 *
        fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8)) + 1 - Bj) fun dB =>
        match grpG e Bt n P Bj x g1 g2 g3 g4 g5 g6 g7 g8 dB with
        | (true, n', P', Bj', x') =>
          sq n' fun n' => sq P' fun P' => sq Bj' fun Bj' => sq x' fun x' =>
            inner e Bt f n' P' Bj' x'
        | _ => (false, n, Bj))

def outer : List ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | [], n, Bt => (true, n, Bt)
  | D :: Ds, n, Bt =>
    match inner (n + W) Bt 10000 n 1 0 (segX (n + 1)) with
    | (true, n', Bj) => sq n' fun n' => sq (Bt + Bj) fun Bt' => outer Ds n' Bt'
    | r => (false, r.2)

end TH

namespace TH
open Nat

lemma beq_true {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h
lemma ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
lemma blt_true {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

lemma lt_of_shr {P B : ℕ} (h : P >>> B = 0) : P < 2 ^ B := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at h
  rcases h with h | h
  · exact absurd h (by positivity)
  · exact h

/-! primorial steps -/
lemma prim_succ (m : ℕ) : primorial (m + 1) = if (m + 1).Prime then (m + 1) * primorial m else primorial m := by
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert]; simp
  · rfl

lemma prim_succ_le (m : ℕ) : primorial (m + 1) ≤ (m + 1) * primorial m := by
  rw [prim_succ]; split_ifs
  · exact le_rfl
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos m)

lemma prim_noprime (n : ℕ) : ∀ k, (∀ m, n < m → m ≤ n + k → ¬ m.Prime) → primorial (n + k) = primorial n
  | 0, _ => rfl
  | k + 1, h => by
    rw [← Nat.add_assoc, prim_succ, if_neg (h _ (by omega) (by omega))]
    exact prim_noprime n k fun m h1 h2 => h m h1 (by omega)

lemma prim_step (n g : ℕ) (h : ∀ m, n < m → m < n + g → ¬ m.Prime) :
    primorial (n + g) ≤ primorial n * fac (n + g) g := by
  rcases g with _ | g
  · simp [fac]
  · have e := prim_noprime n g fun m h1 h2 => h m h1 (by omega)
    have : fac (n + (g + 1)) (g + 1) = n + (g + 1) := rfl
    rw [this, ← Nat.add_assoc, ← e, Nat.mul_comm]
    exact prim_succ_le _

/-! sieve -/
lemma rep_dvd (d : ℕ) : ∀ k j, testBit (rep d k) j = true → d ∣ j
  | 0, j, h => by
    simp only [rep] at h
    rw [testBit_one_eq_true_iff_self_eq_zero] at h; subst h; exact dvd_zero d
  | k + 1, j, h => by
    simp only [rep, testBit_or, testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact rep_dvd d k j h
    · have := rep_dvd d k _ h2
      have e : j = (j - d * 2 ^ k) + d * 2 ^ k := by omega
      rw [e]; exact dvd_add this (dvd_mul_right d _)

lemma mask_comp (a d i : ℕ) (hd : 2 ≤ d) (h : testBit (mask a d) i = true) : ¬ (a + i).Prime := by
  unfold mask at h
  simp only [testBit_mod_two_pow, testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, hs, hb⟩ := h
  have hdv := rep_dvd d _ _ hb
  set q := (a + d - 1) / d
  have hq : a ≤ d * q := by
    have := Nat.div_add_mod (a + d - 1) d
    have := Nat.mod_lt (a + d - 1) (by omega : 0 < d)
    simp only [q]; generalize d * ((a + d - 1) / d) = t at *; omega
  set M := max (d * q) (2 * d)
  have hM : a ≤ M := le_trans hq (le_max_left _ _)
  have hdM : d ∣ M := by
    rcases max_choice (d * q) (2 * d) with h | h <;> simp only [M, h]
    · exact dvd_mul_right d q
    · exact dvd_mul_left d 2
  have h2 : 2 * d ≤ M := le_max_right _ _
  have e : a + i = M + (i - (M - a)) := by omega
  intro hp
  have hdvd : d ∣ a + i := by rw [e]; exact dvd_add hdM hdv
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h1 <;> omega

lemma foldl_or (a i : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    testBit (l.foldl (fun acc d => acc ||| mask a d) acc) i = true →
      testBit acc i = true ∨ ∃ d ∈ l, testBit (mask a d) i = true
  | [], acc, h => Or.inl h
  | d :: l, acc, h => by
    rcases foldl_or a i l _ h with h | ⟨d', hd', h'⟩
    · simp only [testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨d, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', h'⟩

lemma DS_ge : ∀ d ∈ DS, 2 ≤ d := by decide +kernel

attribute [irreducible] W

lemma segX_comp (a i : ℕ) (hi : i < W) (h : testBit (segX a) i = false) : ¬ (a + i).Prime := by
  unfold segX at h
  rw [testBit_xor, testBit_two_pow_sub_one] at h
  rw [decide_eq_true hi] at h
  have hC : testBit (DS.foldl (fun acc d => acc ||| mask a d) 0) i = true := by
    revert h; cases testBit (DS.foldl (fun acc d => acc ||| mask a d) 0) i <;> simp
  rcases foldl_or a i DS 0 hC with h0 | ⟨d, hd, hm⟩
  · simp at h0
  · exact mask_comp a d i (DS_ge d hd) hm

/-! inner loop -/
def Xrel (n e x : ℕ) : Prop := ∀ j, testBit x j = false → n + 1 + j ≤ e → ¬ (n + 1 + j).Prime

lemma Xrel_shift {n e x : ℕ} (h : Xrel n e x) (o : ℕ) : Xrel (n + o) e (x >>> o) := by
  intro j hj hle
  rw [testBit_shiftRight] at hj
  have := h (o + j) hj (by omega)
  rwa [show n + 1 + (o + j) = n + o + 1 + j by omega] at this

lemma sub (n e o g x : ℕ) (hx : Xrel n e x) (hm : ∀ j, j + 1 < g → testBit x (o + j) = false)
    (he : n + o + g ≤ e) : primorial (n + o + g) ≤ primorial (n + o) * fac (n + o + g) g :=
  prim_step _ _ fun m h1 h2 => by
    have := hx (o + (m - (n + o) - 1)) (hm _ (by omega)) (by omega)
    rwa [show n + 1 + (o + (m - (n + o) - 1)) = m by omega] at this

lemma mk_bit (g j : ℕ) (h : j + 1 < g) : testBit (mk g) j = true := by
  unfold mk
  rw [show (2 ^ g - 1) / 2 = (2 ^ g - 1) / 2 ^ 1 by norm_num, testBit_div_two_pow, testBit_two_pow_sub_one]
  simp; omega

lemma sub' (n e o g x a b : ℕ) (hx : Xrel n e x) (hm : ∀ j, j + 1 < g → testBit x (o + j) = false)
    (ha : a = n + o) (hb : b = n + o + g) (he : b ≤ e) : primorial b ≤ primorial a * fac b g := by
  subst ha hb; exact sub n e o g x hx hm he

lemma zbit {x M i : ℕ} (hz : x &&& M = 0) (hM : testBit M i = true) : testBit x i = false := by
  have := congrArg (fun y => testBit y i) hz
  simp only [testBit_and, zero_testBit, hM, Bool.and_true] at this
  exact this

end TH
namespace TH
open Nat

def Hp : ℕ := 7000000

def Good (N : ℕ) : Prop := Hp ≤ N → N ≤ 10000000 → Chebyshev.theta (N : ℝ) < N

lemma grp_sound (e Bt n P Bj x g1 g2 g3 g4 g5 g6 g7 g8 dB : ℕ) (hx : Xrel n e x)
    (hP : primorial n ≤ 2 ^ Bt * P) (h : (grpG e Bt n P Bj x g1 g2 g3 g4 g5 g6 g7 g8 dB).1 = true) :
    ∃ P', (grpG e Bt n P Bj x g1 g2 g3 g4 g5 g6 g7 g8 dB).2 = (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8), P', Bj + dB, x >>> (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) ∧
      primorial (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) ≤ 2 ^ Bt * P' ∧ P' < 2 ^ (Bj + dB) ∧ n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8) ≤ e ∧ (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8) ≤ G ∧
      okc n Bt (Bj + dB) = true := by
  simp only [grpG, sq_eq, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨hM, hG⟩, he⟩, hPB⟩, hok⟩ := h
  have hz := beq_true hM
  have he' := ble_true he
  refine ⟨_, rfl, ?_, lt_of_shr (beq_true hPB), he', ble_true hG, hok⟩
  have m1 : ∀ j, j + 1 < g1 → testBit x (0 + j) = false := fun j hj =>
    zbit hz (by simp [testBit_or, testBit_shiftLeft, mk_bit _ _ hj])
  have m2 : ∀ j, j + 1 < g2 → testBit x (g1 + j) = false := fun j hj =>
    zbit hz (by simp [testBit_or, testBit_shiftLeft, mk_bit _ _ hj])
  have m3 : ∀ j, j + 1 < g3 → testBit x (g1 + g2 + j) = false := fun j hj =>
    zbit hz (by simp [testBit_or, testBit_shiftLeft, mk_bit _ _ hj])
  have m4 : ∀ j, j + 1 < g4 → testBit x (g1 + g2 + g3 + j) = false := fun j hj =>
    zbit hz (by simp [testBit_or, testBit_shiftLeft, mk_bit _ _ hj])
  have m5 : ∀ j, j + 1 < g5 → testBit x (g1 + g2 + g3 + g4 + j) = false := fun j hj =>
    zbit hz (by simp [testBit_or, testBit_shiftLeft, mk_bit _ _ hj])
  have m6 : ∀ j, j + 1 < g6 → testBit x (g1 + g2 + g3 + g4 + g5 + j) = false := fun j hj =>
    zbit hz (by simp [testBit_or, testBit_shiftLeft, mk_bit _ _ hj])
  have m7 : ∀ j, j + 1 < g7 → testBit x (g1 + g2 + g3 + g4 + g5 + g6 + j) = false := fun j hj =>
    zbit hz (by simp [testBit_or, testBit_shiftLeft, mk_bit _ _ hj])
  have m8 : ∀ j, j + 1 < g8 → testBit x (g1 + g2 + g3 + g4 + g5 + g6 + g7 + j) = false := fun j hj =>
    zbit hz (by simp [testBit_or, testBit_shiftLeft, mk_bit _ _ hj])
  have c1 := sub' n e (0) g1 x (n) (n + g1) hx m1 (by ring) (by ring) (by omega)
  have c2 := sub' n e (g1) g2 x (n + g1) (n + g1 + g2) hx m2 (by ring) (by ring) (by omega)
  have c3 := sub' n e (g1 + g2) g3 x (n + g1 + g2) (n + g1 + g2 + g3) hx m3 (by ring) (by ring) (by omega)
  have c4 := sub' n e (g1 + g2 + g3) g4 x (n + g1 + g2 + g3) (n + g1 + g2 + g3 + g4) hx m4 (by ring) (by ring) (by omega)
  have c5 := sub' n e (g1 + g2 + g3 + g4) g5 x (n + g1 + g2 + g3 + g4) (n + g1 + g2 + g3 + g4 + g5) hx m5 (by ring) (by ring) (by omega)
  have c6 := sub' n e (g1 + g2 + g3 + g4 + g5) g6 x (n + g1 + g2 + g3 + g4 + g5) (n + g1 + g2 + g3 + g4 + g5 + g6) hx m6 (by ring) (by ring) (by omega)
  have c7 := sub' n e (g1 + g2 + g3 + g4 + g5 + g6) g7 x (n + g1 + g2 + g3 + g4 + g5 + g6) (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) hx m7 (by ring) (by ring) (by omega)
  have c8 := sub' n e (g1 + g2 + g3 + g4 + g5 + g6 + g7) g8 x (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) hx m8 (by ring) (by ring) (by omega)
  calc primorial (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) ≤ primorial (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8 := c8
    _ ≤ primorial (n + g1 + g2 + g3 + g4 + g5 + g6) * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8 := by
        have := Nat.mul_le_mul_right (fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8) c7
        simpa only [Nat.mul_assoc] using this
    _ ≤ primorial (n + g1 + g2 + g3 + g4 + g5) * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8 := by
        have := Nat.mul_le_mul_right (fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8) c6
        simpa only [Nat.mul_assoc] using this
    _ ≤ primorial (n + g1 + g2 + g3 + g4) * fac (n + g1 + g2 + g3 + g4 + g5) g5 * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8 := by
        have := Nat.mul_le_mul_right (fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8) c5
        simpa only [Nat.mul_assoc] using this
    _ ≤ primorial (n + g1 + g2 + g3) * fac (n + g1 + g2 + g3 + g4) g4 * fac (n + g1 + g2 + g3 + g4 + g5) g5 * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8 := by
        have := Nat.mul_le_mul_right (fac (n + g1 + g2 + g3 + g4 + g5) g5 * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8) c4
        simpa only [Nat.mul_assoc] using this
    _ ≤ primorial (n + g1 + g2) * fac (n + g1 + g2 + g3) g3 * fac (n + g1 + g2 + g3 + g4) g4 * fac (n + g1 + g2 + g3 + g4 + g5) g5 * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8 := by
        have := Nat.mul_le_mul_right (fac (n + g1 + g2 + g3 + g4) g4 * fac (n + g1 + g2 + g3 + g4 + g5) g5 * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8) c3
        simpa only [Nat.mul_assoc] using this
    _ ≤ primorial (n + g1) * fac (n + g1 + g2) g2 * fac (n + g1 + g2 + g3) g3 * fac (n + g1 + g2 + g3 + g4) g4 * fac (n + g1 + g2 + g3 + g4 + g5) g5 * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8 := by
        have := Nat.mul_le_mul_right (fac (n + g1 + g2 + g3) g3 * fac (n + g1 + g2 + g3 + g4) g4 * fac (n + g1 + g2 + g3 + g4 + g5) g5 * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8) c2
        simpa only [Nat.mul_assoc] using this
    _ ≤ primorial (n) * fac (n + g1) g1 * fac (n + g1 + g2) g2 * fac (n + g1 + g2 + g3) g3 * fac (n + g1 + g2 + g3 + g4) g4 * fac (n + g1 + g2 + g3 + g4 + g5) g5 * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8 := by
        have := Nat.mul_le_mul_right (fac (n + g1 + g2) g2 * fac (n + g1 + g2 + g3) g3 * fac (n + g1 + g2 + g3 + g4) g4 * fac (n + g1 + g2 + g3 + g4 + g5) g5 * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8) c1
        simpa only [Nat.mul_assoc] using this
    _ ≤ 2 ^ Bt * P * (fac (n + g1) g1 * fac (n + g1 + g2) g2 * fac (n + g1 + g2 + g3) g3 * fac (n + g1 + g2 + g3 + g4) g4 * fac (n + g1 + g2 + g3 + g4 + g5) g5 * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8) := by
        have := Nat.mul_le_mul_right (fac (n + g1) g1 * fac (n + g1 + g2) g2 * fac (n + g1 + g2 + g3) g3 * fac (n + g1 + g2 + g3 + g4) g4 * fac (n + g1 + g2 + g3 + g4 + g5) g5 * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8) hP
        simpa only [Nat.mul_assoc] using this
    _ = 2 ^ Bt * (P * (fac (n + g1) g1 * fac (n + g1 + g2) g2 * fac (n + g1 + g2 + g3) g3 * fac (n + g1 + g2 + g3 + g4) g4 * fac (n + g1 + g2 + g3 + g4 + g5) g5 * fac (n + g1 + g2 + g3 + g4 + g5 + g6) g6 * fac (n + g1 + g2 + g3 + g4 + g5 + g6 + g7) g7 * fac (n + (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8)) g8)) := by ring

end TH

namespace TH
open Nat

lemma theta_nat (m : ℕ) : Chebyshev.theta (m : ℝ) = Real.log (primorial m) := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]

lemma claim (n m Bt B P N : ℕ) (hprim : primorial m ≤ 2 ^ Bt * P) (hP : P < 2 ^ B)
    (hok : okc n Bt B = true) (hnm : m ≤ n + G) (h1 : n ≤ N) (h2 : N ≤ m) : Good N := by
  intro hN1 hN2
  unfold okc at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with (hok | hok) | hok
  · have := blt_true hok; simp only [Hp, H, G] at *; omega
  · have := blt_true hok; omega
  · have hlt := blt_true hok
    have hpm : primorial m < 2 ^ (Bt + B) := by
      rw [pow_add]; exact lt_of_le_of_lt hprim (Nat.mul_lt_mul_of_pos_left hP (by positivity))
    have hθ : Chebyshev.theta (N : ℝ) ≤ Chebyshev.theta (m : ℝ) := Chebyshev.theta_mono (by exact_mod_cast h2)
    rw [theta_nat, theta_nat] at hθ
    have hpos : (0 : ℝ) < primorial m := by exact_mod_cast primorial_pos m
    have hlog : Real.log (primorial m) < (Bt + B : ℕ) * Real.log 2 := by
      rw [← Real.log_pow]
      exact Real.log_lt_log hpos (by exact_mod_cast hpm)
    have hl2 := Real.log_two_lt_d9
    have hc : ((Bt + B : ℕ) : ℝ) * (C2 : ℝ) < (n : ℝ) * (KK : ℝ) := by exact_mod_cast hlt
    have hK : (C2 : ℝ) / KK ≥ 0.6931471808 := by simp only [C2, KK]; norm_num
    have hBB : (0 : ℝ) ≤ ((Bt + B : ℕ) : ℝ) := by positivity
    have hKp : (0 : ℝ) < KK := by simp only [KK]; norm_num
    have : ((Bt + B : ℕ) : ℝ) * Real.log 2 ≤ ((Bt + B : ℕ) : ℝ) * ((C2 : ℝ) / KK) :=
      mul_le_mul_of_nonneg_left (by linarith) hBB
    have : ((Bt + B : ℕ) : ℝ) * ((C2 : ℝ) / KK) < n := by
      rw [← mul_div_assoc, div_lt_iff₀ hKp]; exact hc
    have : (n : ℝ) ≤ N := by exact_mod_cast h1
    rw [theta_nat]
    linarith

theorem inner_sound (e Bt : ℕ) : ∀ f n P Bj x, Xrel n e x → primorial n ≤ 2 ^ Bt * P →
    (inner e Bt f n P Bj x).1 = true →
    (inner e Bt f n P Bj x).2.1 = e ∧ primorial e ≤ 2 ^ (Bt + (inner e Bt f n P Bj x).2.2) ∧
      ∀ N, n ≤ N → N ≤ e → Good N
  | 0, n, P, Bj, x, _, _, h => by simp [inner] at h
  | f + 1, n, P, Bj, x, hx, hP, h => by
    simp only [inner] at h ⊢
    cases hD : Nat.beq x 0
    · simp only [hD, cond_false, sq_eq] at h ⊢
      split at h
      · rename_i n' P' Bj' x' hg
        obtain ⟨P'', hr, hprim, hPlt, hne, hS, hok⟩ := grp_sound e Bt n P Bj x _ _ _ _ _ _ _ _ _ hx hP (by rw [hg])
        rw [hg] at hr
        simp only [Prod.mk.injEq] at hr
        obtain ⟨h1', h2', h3', h4'⟩ := hr
        subst h2' h3'
        rw [← h1'] at hprim hne
        have hx' : Xrel n' e x' := by rw [h1', h4']; exact Xrel_shift hx _
        obtain ⟨r1, r2, r3⟩ := inner_sound e Bt f _ _ _ _ hx' hprim h
        refine ⟨r1, r2, fun N h1 h2 => ?_⟩
        by_cases hN : N ≤ n'
        · exact claim n n' Bt _ _ N hprim hPlt hok (by omega) h1 hN
        · exact r3 N (by omega) h2
      · simp at h
    · simp only [hD, cond_true] at h ⊢
      have hx0 := beq_true hD
      cases hc : (Nat.ble (e - n) G && Nat.ble n e && Nat.beq (P >>> Bj) 0 && okc n Bt Bj)
      · simp [hc] at h
      · simp only [hc, cond_true]
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨hG, hne⟩, hPB⟩, hok⟩ := hc
        have hne := ble_true hne
        have hG := ble_true hG
        have hPlt := lt_of_shr (beq_true hPB)
        have hnp : ∀ k, n + k ≤ e → primorial (n + k) = primorial n := fun k hk =>
          prim_noprime n k fun m h1 h2 => by
            have := hx (m - n - 1) (by rw [hx0]; exact zero_testBit _) (by omega)
            rwa [show n + 1 + (m - n - 1) = m by omega] at this
        have he : primorial e = primorial n := by
          have := hnp (e - n) (by omega); rwa [show n + (e - n) = e by omega] at this
        have hprim : primorial e ≤ 2 ^ Bt * P := he ▸ hP
        refine ⟨by simp, ?_, fun N h1 h2 => claim n e Bt Bj P N hprim hPlt hok (by omega) h1 h2⟩
        rw [pow_add]; exact le_trans hprim (Nat.mul_le_mul_left _ hPlt.le)

end TH
namespace TH
open Nat

lemma Xrel_init (n : ℕ) : Xrel n (n + W) (segX (n + 1)) := fun j hj hle =>
  segX_comp (n + 1) j (by omega) hj

theorem outer_sound : ∀ Ds n Bt, primorial n ≤ 2 ^ Bt → (outer Ds n Bt).1 = true →
    primorial (outer Ds n Bt).2.1 ≤ 2 ^ (outer Ds n Bt).2.2 ∧
    ∀ N, n ≤ N → N < (outer Ds n Bt).2.1 → Good N
  | [], n, Bt, hP, h => by
    simp only [outer]
    exact ⟨hP, fun N h1 h2 => absurd h2 (by omega)⟩
  | D :: Ds, n, Bt, hP, h => by
    simp only [outer] at h
    split at h
    · rename_i n' Bj hi
      simp only [sq_eq] at h
      have := inner_sound (n + W) Bt 10000 n 1 0 (segX (n + 1)) (Xrel_init n) (by simpa using hP) (by rw [hi])
      rw [hi] at this
      obtain ⟨r1, r2, r3⟩ := this
      simp only at r1 r2
      subst r1
      have ih := outer_sound Ds (n + W) (Bt + Bj) r2 h
      have e : outer (D :: Ds) n Bt = outer Ds (n + W) (Bt + Bj) := by
        simp only [outer, hi, sq_eq]
      rw [e]
      refine ⟨ih.1, fun N h1 h2 => ?_⟩
      by_cases hN : N ≤ n + W
      · exact r3 N h1 hN
      · exact ih.2 N (by omega) h2
    · simp at h

theorem chain (Ds : List ℕ) (n Bt n' Bt' : ℕ) (hP : primorial n ≤ 2 ^ Bt)
    (h : outer Ds n Bt = (true, n', Bt')) :
    primorial n' ≤ 2 ^ Bt' ∧ ∀ N, n ≤ N → N < n' → Good N := by
  have := outer_sound Ds n Bt hP (by rw [h])
  rw [h] at this
  exact this

theorem ok1 : outer SD1 1 0 = (true, 1048577, 1510937) := by decide +kernel

theorem ok2 : outer SD2 1048577 1510937 = (true, 2097153, 3023382) := by decide +kernel

theorem ok3 : outer SD3 2097153 3023382 = (true, 3145729, 4535137) := by decide +kernel

theorem ok4 : outer SD4 3145729 4535137 = (true, 4194305, 6048140) := by decide +kernel

theorem ok5 : outer SD5 4194305 6048140 = (true, 5242881, 7560977) := by decide +kernel

theorem ok6 : outer SD6 5242881 7560977 = (true, 6291457, 9072514) := by decide +kernel

theorem ok7 : outer SD7 6291457 9072514 = (true, 7340033, 10585991) := by decide +kernel

theorem ok8 : outer SD8 7340033 10585991 = (true, 8388609, 12097433) := by decide +kernel

theorem ok9 : outer SD9 8388609 12097433 = (true, 9437185, 13610135) := by decide +kernel

theorem ok10 : outer SD10 9437185 13610135 = (true, 10027009, 14459398) := by decide +kernel

theorem theta_lt (N : ℕ) (h1 : 7000000 ≤ N) (h2 : N ≤ 10000000) : Chebyshev.theta (N : ℝ) < N := by
  have c1 := chain SD1 1 0 1048577 1510937 (by decide) ok1
  have c2 := chain SD2 1048577 1510937 2097153 3023382 c1.1 ok2
  have c3 := chain SD3 2097153 3023382 3145729 4535137 c2.1 ok3
  have c4 := chain SD4 3145729 4535137 4194305 6048140 c3.1 ok4
  have c5 := chain SD5 4194305 6048140 5242881 7560977 c4.1 ok5
  have c6 := chain SD6 5242881 7560977 6291457 9072514 c5.1 ok6
  have c7 := chain SD7 6291457 9072514 7340033 10585991 c6.1 ok7
  have c8 := chain SD8 7340033 10585991 8388609 12097433 c7.1 ok8
  have c9 := chain SD9 8388609 12097433 9437185 13610135 c8.1 ok9
  have c10 := chain SD10 9437185 13610135 10027009 14459398 c9.1 ok10
  have hH : Hp ≤ N := by simp only [Hp]; omega
  by_cases g1 : N < 1048577
  · exact c1.2 N (by omega) g1 hH h2
  by_cases g2 : N < 2097153
  · exact c2.2 N (by omega) g2 hH h2
  by_cases g3 : N < 3145729
  · exact c3.2 N (by omega) g3 hH h2
  by_cases g4 : N < 4194305
  · exact c4.2 N (by omega) g4 hH h2
  by_cases g5 : N < 5242881
  · exact c5.2 N (by omega) g5 hH h2
  by_cases g6 : N < 6291457
  · exact c6.2 N (by omega) g6 hH h2
  by_cases g7 : N < 7340033
  · exact c7.2 N (by omega) g7 hH h2
  by_cases g8 : N < 8388609
  · exact c8.2 N (by omega) g8 hH h2
  by_cases g9 : N < 9437185
  · exact c9.2 N (by omega) g9 hH h2
  exact c10.2 N (by omega) (by omega) hH h2

end TH

theorem solution (x : ℝ) (hx : 7 * (10 : ℝ) ^ 6 < x) (hx' : x ≤ 10 ^ 7) :
    Chebyshev.theta x < x := by
  rw [Chebyshev.theta_eq_theta_coe_floor]
  have h0 : 0 ≤ x := by linarith
  have hN1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le h0
  have hN2 : 7000000 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hN3 : ⌊x⌋₊ ≤ 10000000 := by
    have := Nat.floor_le_floor (R := ℝ) hx'
    have e : ⌊((10 : ℝ) ^ 7)⌋₊ = 10000000 := by norm_num
    omega
  have := TH.theta_lt _ hN2 hN3
  linarith

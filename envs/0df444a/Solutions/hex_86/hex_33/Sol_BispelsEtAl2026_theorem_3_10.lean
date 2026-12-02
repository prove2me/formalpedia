-- Prove2me | solution 1 for BispelsEtAl2026.theorem_3_10
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:53:03.282126+00:00
-- url     : https://prove2.me/submissions/417c3e31-1a51-42d3-bbef-c646e2af3e87

import Definitions.hex_ee.hex_d6.Def_BispelsEtAl2026_Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

open BispelsEtAl2026 Finset

namespace BE

/-- `S x t = 1 + x + ⋯ + x^{t-1}`. -/
def S (x t : ℕ) : ℕ := ∑ i ∈ range t, x ^ i

theorem S_add (x t w : ℕ) : S x (t + w) = S x t + x ^ t * S x w := by
  unfold S
  rw [sum_range_add, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_add]

theorem S_mod_base {x x0 p : ℕ} (h : x % p = x0 % p) (t : ℕ) : S x t % p = S x0 t % p := by
  unfold S
  rw [sum_nat_mod, eq_comm, sum_nat_mod, eq_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Nat.pow_mod, h, ← Nat.pow_mod]

theorem S_period {x w p : ℕ} (hp : p ∣ x * S x w) (t : ℕ) (ht : 1 ≤ t) :
    S x (t + w) ≡ S x t [MOD p] := by
  rw [S_add]
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have : p ∣ x ^ (u + 1) * S x w := by
    rw [pow_succ, mul_assoc]; exact Dvd.dvd.mul_left hp _
  have h0 : x ^ (u + 1) * S x w ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 this
  simpa using (Nat.ModEq.add_left (S x (u + 1)) h0)

theorem S_reduce {x w p r : ℕ} (hp : p ∣ x * S x w) (hr : 1 ≤ r) (t : ℕ) (_hw : 0 < w)
    (ht : t % w = r % w) (hrt : r ≤ t) : S x t ≡ S x r [MOD p] := by
  obtain ⟨j, hj⟩ : ∃ j, t = r + w * j := by
    refine ⟨(t - r) / w, ?_⟩
    have : w ∣ t - r := (Nat.modEq_iff_dvd' hrt).1 ht.symm
    rw [Nat.mul_div_cancel' this]; omega
  subst hj
  clear ht hrt
  induction j with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ j ih =>
    rw [show r + w * (j + 1) = (r + w * j) + w by ring]
    exact (S_period hp _ (by omega)).trans ih

theorem S_ge (x t : ℕ) (ht : 2 ≤ t) : 1 + x ≤ S x t := by
  unfold S
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
  rw [sum_range_succ', sum_range_succ']
  simp only [pow_zero, zero_add, pow_one]
  omega

theorem pow_period24 {m : ℕ} (h : 2 ^ 24 % m = 1 % m) (n : ℕ) : 2 ^ n ≡ 2 ^ (n % 24) [MOD m] := by
  have h' : (2 ^ 24) ^ (n / 24) ≡ 1 ^ (n / 24) [MOD m] := Nat.ModEq.pow _ h
  rw [one_pow] at h'
  have := h'.mul_right (2 ^ (n % 24))
  rwa [one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at this

def chkS (k0 : ℕ) (Ps : List ℕ) : Bool :=
  (List.range 24).all fun s => Ps.any fun p => (k0 * 2 ^ s + 1) % p == 0

def chkR (k0 : ℕ) (Ps : List ℕ) : Bool :=
  (List.range 24).all fun s => Ps.any fun p => (k0 * 2 ^ s) % p == 1 % p

theorem composite_of_dvd {N p : ℕ} (hp : 2 ≤ p) (hpN : p < N) (hd : p ∣ N) : IsComposite N :=
  ⟨by omega, Nat.not_prime_of_dvd_of_lt hd hp hpN⟩

/-- Data shared by the Sierpiński and Riesel arguments. -/
structure Setup (x x0 c w r : ℕ) (Ps : List ℕ) : Prop where
  hr : 2 ≤ r
  hw : 0 < w
  hP : ∀ p ∈ Ps, 2 ≤ p ∧ p + 1 < c * (1 + x) ∧ x % p = x0 % p ∧ p ∣ x0 * S x0 w ∧
    2 ^ 24 % p = 1 % p
  h2 : x % 2 = x0 % 2 ∧ 2 ∣ x0 * S x0 w
  hodd : (c * S x0 r) % 2 = 1

theorem k_mod {x x0 c w r : ℕ} {Ps : List ℕ} (hs : Setup x x0 c w r Ps) {p : ℕ}
    (hxp : x % p = x0 % p) (hpd : p ∣ x0 * S x0 w) (t : ℕ) (ht : t % w = r % w)
    (hrt : r ≤ t) : c * S x t ≡ c * S x0 r [MOD p] := by
  have h1 : S x t ≡ S x0 t [MOD p] := S_mod_base hxp t
  have h2 : S x0 t ≡ S x0 r [MOD p] := S_reduce hpd (by have := hs.hr; omega) t hs.hw ht hrt
  exact (h1.trans h2).mul_left c

theorem odd_k {x x0 c w r : ℕ} {Ps : List ℕ} (hs : Setup x x0 c w r Ps) (t : ℕ)
    (ht : t % w = r % w) (hrt : r ≤ t) : Odd (c * S x t) := by
  have h := k_mod hs hs.h2.1 hs.h2.2 t ht hrt
  unfold Nat.ModEq at h
  rw [Nat.odd_iff, h]; exact hs.hodd

theorem sier_gen {x x0 c w r : ℕ} {Ps : List ℕ} (hs : Setup x x0 c w r Ps)
    (htab : chkS (c * S x0 r) Ps = true) (t : ℕ) (ht : t % w = r % w) (hrt : r ≤ t) :
    IsSierpinski (c * S x t) := by
  refine ⟨odd_k hs t ht hrt, fun n _ => ?_⟩
  have hcheck := List.all_eq_true.1 htab (n % 24) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  simp only [List.any_eq_true, beq_iff_eq] at hcheck
  obtain ⟨p, hp, hp0⟩ := hcheck
  obtain ⟨hp2, hpc, hxp, hpd, hper⟩ := hs.hP p hp
  have hk : c * (1 + x) ≤ c * S x t := Nat.mul_le_mul_left c (S_ge x t (by have := hs.hr; omega))
  have hbig : p < c * S x t * 2 ^ n + 1 := by
    have : c * S x t ≤ c * S x t * 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  refine composite_of_dvd hp2 hbig ?_
  have h1 : c * S x t * 2 ^ n + 1 ≡ c * S x0 r * 2 ^ (n % 24) + 1 [MOD p] :=
    ((k_mod hs hxp hpd t ht hrt).mul (pow_period24 hper n)).add_right 1
  exact Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hp0)))

theorem ries_gen {x x0 c w r : ℕ} {Ps : List ℕ} (hs : Setup x x0 c w r Ps)
    (htab : chkR (c * S x0 r) Ps = true) (t : ℕ) (ht : t % w = r % w) (hrt : r ≤ t) :
    IsRiesel (c * S x t) := by
  refine ⟨odd_k hs t ht hrt, fun n _ => ?_⟩
  have hcheck := List.all_eq_true.1 htab (n % 24) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  simp only [List.any_eq_true, beq_iff_eq] at hcheck
  obtain ⟨p, hp, hp0⟩ := hcheck
  obtain ⟨hp2, hpc, hxp, hpd, hper⟩ := hs.hP p hp
  have hk : c * (1 + x) ≤ c * S x t := Nat.mul_le_mul_left c (S_ge x t (by have := hs.hr; omega))
  have hge : c * S x t ≤ c * S x t * 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
  refine composite_of_dvd hp2 (by omega) ?_
  have h1 : c * S x t * 2 ^ n ≡ c * S x0 r * 2 ^ (n % 24) [MOD p] :=
    (k_mod hs hxp hpd t ht hrt).mul (pow_period24 hper n)
  have h2 : c * S x t * 2 ^ n - 1 + 1 ≡ 0 + 1 [MOD p] := by
    rw [Nat.sub_add_cancel (by omega), zero_add]; exact h1.trans hp0
  exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_right_cancel' 1 h2)

/-- The repinteger in terms of `S`. -/
theorem repinteger_eq (b k t : ℕ) (hb : 2 ≤ b ^ digitLength b k) :
    repinteger b k t = k * S (b ^ digitLength b k) t := by
  unfold repinteger S
  rw [Nat.geomSum_eq hb, pow_mul]

theorem repstring_eq (b k z t : ℕ) (hb : 2 ≤ b ^ (z + digitLength b k)) :
    repstring b k z t = k * S (b ^ (z + digitLength b k)) t := by
  unfold repstring S
  rw [Nat.geomSum_eq hb, pow_mul]

theorem S_eq (x t : ℕ) (hx : 2 ≤ x) : S x t = (x ^ t - 1) / (x - 1) := Nat.geomSum_eq hx t

theorem log2_18107 : digitLength 2 18107 = 15 := by
  unfold digitLength; rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 14) (by norm_num) (by norm_num)]

theorem log2_659 : digitLength 2 659 = 10 := by
  unfold digitLength; rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 9) (by norm_num) (by norm_num)]

theorem log_small {b k : ℕ} (h : k < b) : digitLength b k = 1 := by
  unfold digitLength; rw [Nat.log_eq_zero_iff.2 (Or.inl h)]

end BE

open BE

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000 in
theorem solution (b t : ℕ) (hb : 2 ≤ b) (hbM : b % 11184810 = 180) (ht0 : 0 < t)
    (ht : t % 240 = 171) : 101 < b ∧ IsRiesel (repinteger b 101 t) := by
  have hbx : 180 ≤ b := by omega
  have hcb : 101 < b := by omega
  refine ⟨hcb, ?_⟩
  rw [repinteger_eq _ _ _ (by rw [log_small hcb, pow_one]; exact hb), log_small hcb, pow_one]
  have hfix : ∀ p ∈ ([3, 5, 7, 13, 17, 241] : List ℕ), 2 ≤ p ∧ p + 1 < 101 * (1 + 180) ∧
      p ∣ 11184810 ∧ p ∣ 180 * S 180 240 ∧ 2 ^ 24 % p = 1 % p := by
    rw [S_eq _ _ (by norm_num)]; decide
  have hs : Setup b 180 101 240 171 [3, 5, 7, 13, 17, 241] := by
    refine ⟨by norm_num, by norm_num, fun p hp => ?_, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hfix p hp
      refine ⟨h1, lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ (by omega)), ?_, h4, h5⟩
      rw [← Nat.mod_mod_of_dvd b h3, hbM]
    · rw [← Nat.mod_mod_of_dvd b (show 2 ∣ 11184810 by norm_num), hbM]
    · rw [S_eq _ _ (by norm_num)]; decide
    · rw [S_eq _ _ (by norm_num)]; decide
  exact ries_gen hs (by rw [S_eq _ _ (by norm_num)]; decide) t (by omega) (by omega)

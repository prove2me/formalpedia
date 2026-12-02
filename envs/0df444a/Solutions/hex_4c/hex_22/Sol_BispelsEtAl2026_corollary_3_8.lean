-- Prove2me | solution 1 for BispelsEtAl2026.corollary_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:57:46.006751+00:00
-- url     : https://prove2.me/submissions/21bf83d7-6d83-4254-b585-9d22d0b01612

import Definitions.hex_ee.hex_d6.Def_BispelsEtAl2026_Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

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


/-! ### The covering-system method -/

/-- Fermat-type lemma: if `p` is prime, `p ∣ M` and `p - 1 ∣ M`, then `p ∣ x · S x (M s)`. -/
theorem dvd_x_S (p x M s : ℕ) (hp : p.Prime) (h1 : p ∣ M) (h2 : p - 1 ∣ M) :
    p ∣ x * S x (M * s) := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast [S]
  by_cases hx0 : (x : ZMod p) = 0
  · rw [hx0, zero_mul]
  by_cases hx1 : (x : ZMod p) = 1
  · rw [hx1]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul]
    have : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h1
    rw [Nat.cast_mul, this, zero_mul]
  · have hsub : (x : ZMod p) - 1 ≠ 0 := sub_ne_zero.2 hx1
    have hgeom := geom_sum_mul (x : ZMod p) (M * s)
    have hpow : (x : ZMod p) ^ (M * s) = 1 := by
      obtain ⟨q, hq⟩ := h2
      rw [hq, mul_assoc, pow_mul, ZMod.pow_card_sub_one_eq_one hx0, one_pow]
    rw [hpow, sub_self] at hgeom
    have hsum : ∑ i ∈ range (M * s), (x : ZMod p) ^ i = 0 :=
      (mul_eq_zero.1 hgeom).resolve_right hsub
    rw [hsum, mul_zero]

theorem S_one_mod (p x M s : ℕ) (hp : p.Prime) (h1 : p ∣ M) (h2 : p - 1 ∣ M) :
    S x (1 + M * s) ≡ 1 [MOD p] := by
  rw [S_add, show S x 1 = 1 by simp [S], pow_one]
  have := Nat.modEq_zero_iff_dvd.2 (dvd_x_S p x M s hp h1 h2)
  simpa using this.add_left 1

/-- The product of the moduli is a multiple of each modulus. -/
theorem mod_dvd_prod (C : List (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ) (hc : c ∈ C) :
    c.2.1 ∣ (C.map fun c => c.2.1).prod :=
  List.dvd_prod (List.mem_map.2 ⟨c, hc, rfl⟩)

/-- From the covering: every `n` lies in a class `r (mod m)` of the system. -/
theorem cover_nat (C : List (ℕ × ℕ × ℕ)) (hcov : IsCoveringSystem (C.map fun c => (c.1, c.2.1)))
    (n : ℕ) : ∃ c ∈ C, n ≡ c.1 [MOD c.2.1] := by
  obtain ⟨c', hc', hmod⟩ := hcov n
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
  exact ⟨c, hc, Int.natCast_modEq_iff.1 hmod⟩

/-- `2^n ≡ 2^r (mod p)` when `n ≡ r (mod m)` and `p ∣ 2^m − 1`. -/
theorem two_pow_mod {p m n r : ℕ} (_hm : 0 < m) (hpm : p ∣ 2 ^ m - 1) (hnr : n ≡ r [MOD m]) :
    2 ^ n ≡ 2 ^ r [MOD p] := by
  have h1 : 2 ^ m ≡ 1 [MOD p] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).2 hpm).symm
  have hn : 2 ^ n = 2 ^ (n % m) * (2 ^ m) ^ (n / m) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have hr : 2 ^ r = 2 ^ (r % m) * (2 ^ m) ^ (r / m) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have hnr' : n % m = r % m := hnr
  rw [hn, hr, hnr']
  exact ((Nat.ModEq.refl _).mul ((h1.pow _).trans (by rw [one_pow]))).trans
    ((Nat.ModEq.refl _).mul ((h1.pow _).trans (by rw [one_pow]))).symm

end BE

open BE

namespace BE

/-- Theorem 3.4, with the covering stated over the natural numbers. -/
theorem ries_rep (k : ℕ) (C : List (ℕ × ℕ × ℕ))
    (hcovN : ∀ n : ℕ, ∃ c ∈ C, n ≡ c.1 [MOD c.2.1])
    (hprop : ∀ c ∈ C, 0 < c.2.1 ∧ c.2.2.Prime ∧ c.2.2 ∣ 2 ^ c.2.1 - 1 ∧ c.2.2 ∣ k * 2 ^ c.1 - 1)
    (hk : IsRiesel k) (x : ℕ) :
    ∃ M, 0 < M ∧ ∀ s, IsRiesel (k * S x (1 + M * s)) := by
  set M := 2 * (C.map fun c => c.2.2 * (c.2.2 - 1)).prod with hM
  have hMpos : 0 < M := by
    have : 0 < (C.map fun c => c.2.2 * (c.2.2 - 1)).prod := by
      apply List.prod_pos
      intro a ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      have := (hprop c hc).2.1.two_le
      exact Nat.mul_pos (by omega) (by omega)
    omega
  have hdivM : ∀ c ∈ C, c.2.2 ∣ M ∧ c.2.2 - 1 ∣ M := by
    intro c hc
    have h : c.2.2 * (c.2.2 - 1) ∣ (C.map fun c => c.2.2 * (c.2.2 - 1)).prod :=
      List.dvd_prod (List.mem_map.2 ⟨c, hc, rfl⟩)
    exact ⟨((dvd_mul_right _ _).trans h).mul_left 2, ((dvd_mul_left _ _).trans h).mul_left 2⟩
  refine ⟨M, hMpos, fun s => ?_⟩
  have hS1 : ∀ p, p.Prime → p ∣ M → p - 1 ∣ M → k * S x (1 + M * s) ≡ k [MOD p] := by
    intro p hp h1 h2
    simpa using (S_one_mod p x M s hp h1 h2).mul_left k
  refine ⟨?_, fun n hn => ?_⟩
  · have h := hS1 2 Nat.prime_two (dvd_mul_right 2 _) (by simp)
    rw [Nat.odd_iff, h]; exact Nat.odd_iff.1 hk.1
  · obtain ⟨c, hc, hmod⟩ := hcovN n
    obtain ⟨hm, hp, hpm, hpk⟩ := hprop c hc
    obtain ⟨h1, h2⟩ := hdivM c hc
    have h2n := two_pow_mod hm hpm hmod
    obtain ⟨hgt, hnp⟩ := hk.2 n hn
    have hk1 : 1 ≤ k := hk.1.pos
    have hS : 1 ≤ S x (1 + M * s) := by
      unfold S; rw [show 1 + M * s = (M * s) + 1 by ring, sum_range_succ']; simp
    have hK : 1 ≤ k * S x (1 + M * s) * 2 ^ n :=
      Nat.mul_pos (Nat.mul_pos (by omega) hS) (by positivity)
    have hk2 : 1 ≤ k * 2 ^ n := Nat.mul_pos (by omega) (by positivity)
    have hk3 : 1 ≤ k * 2 ^ c.1 := Nat.mul_pos (by omega) (by positivity)
    have hcong : k * S x (1 + M * s) * 2 ^ n - 1 + 1 ≡ k * 2 ^ c.1 - 1 + 1 [MOD c.2.2] := by
      rw [Nat.sub_add_cancel hK, Nat.sub_add_cancel hk3]; exact (hS1 _ hp h1 h2).mul h2n
    have hdvd : c.2.2 ∣ k * S x (1 + M * s) * 2 ^ n - 1 :=
      Nat.modEq_zero_iff_dvd.1 ((Nat.ModEq.add_right_cancel' 1 hcong).trans
        (Nat.modEq_zero_iff_dvd.2 hpk))
    have hkn : k * 2 ^ n - 1 + 1 ≡ k * 2 ^ c.1 - 1 + 1 [MOD c.2.2] := by
      rw [Nat.sub_add_cancel hk2, Nat.sub_add_cancel hk3]; exact h2n.mul_left k
    have hdvd' : c.2.2 ∣ k * 2 ^ n - 1 :=
      Nat.modEq_zero_iff_dvd.1 ((Nat.ModEq.add_right_cancel' 1 hkn).trans
        (Nat.modEq_zero_iff_dvd.2 hpk))
    have hne : k * 2 ^ n - 1 ≠ c.2.2 := fun h => hnp (h ▸ hp)
    have hle : c.2.2 ≤ k * 2 ^ n - 1 := Nat.le_of_dvd (by omega) hdvd'
    have hmono : k * 2 ^ n ≤ k * S x (1 + M * s) * 2 ^ n := by
      have : k ≤ k * S x (1 + M * s) := Nat.le_mul_of_pos_right _ hS
      exact Nat.mul_le_mul_right (2 ^ n) this
    exact composite_of_dvd hp.two_le (by omega) hdvd

theorem S_strictMono {x : ℕ} (hx : 1 ≤ x) : StrictMono (S x) := by
  apply strictMono_nat_of_lt_succ
  intro t
  unfold S
  rw [sum_range_succ]
  have := Nat.one_le_pow t x hx
  omega

/-- The explicit covering of 509203: `(r, m, p)`. -/
def C509203 : List (ℕ × ℕ × ℕ) :=
  [(0, 2, 3), (1, 4, 5), (2, 3, 7), (7, 12, 13), (7, 8, 17), (3, 24, 241)]

theorem C509203_cov : ∀ n : ℕ, ∃ c ∈ C509203, n ≡ c.1 [MOD c.2.1] := by
  have htab : ∀ r < 24, ∃ c ∈ C509203, c.2.1 ∣ 24 ∧ r % c.2.1 = c.1 % c.2.1 := by decide
  intro n
  obtain ⟨c, hc, hd, hr⟩ := htab (n % 24) (Nat.mod_lt _ (by norm_num))
  exact ⟨c, hc, by unfold Nat.ModEq; rw [← hr, Nat.mod_mod_of_dvd n hd]⟩

theorem C509203_prop : ∀ c ∈ C509203, (0 < c.2.1 ∧ c.2.2.Prime ∧ c.2.2 ∣ 2 ^ c.2.1 - 1 ∧
    c.2.2 ∣ 509203 * 2 ^ c.1 - 1) ∧ c.2.2 < 1000 := by
  simp only [C509203, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num

theorem ries509203 : IsRiesel 509203 := by
  refine ⟨by decide, fun n hn => ?_⟩
  obtain ⟨c, hc, hmod⟩ := C509203_cov n
  obtain ⟨⟨hm, hp, hpm, hpk⟩, hlt⟩ := C509203_prop c hc
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ c.1 := Nat.one_le_two_pow
  have hdvd : c.2.2 ∣ 509203 * 2 ^ n - 1 := by
    have hkn : 509203 * 2 ^ n - 1 + 1 ≡ 509203 * 2 ^ c.1 - 1 + 1 [MOD c.2.2] := by
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
      exact (two_pow_mod hm hpm hmod).mul_left _
    exact Nat.modEq_zero_iff_dvd.1 ((Nat.ModEq.add_right_cancel' 1 hkn).trans
      (Nat.modEq_zero_iff_dvd.2 hpk))
  exact composite_of_dvd hp.two_le (by omega) hdvd

end BE

theorem solution (b : ℕ) (hb : 509203 < b) :
    {N : ℕ | ∃ d t : ℕ, 0 < d ∧ d < b ∧ 0 < t ∧ N = repinteger b d t ∧ IsRiesel N}.Infinite := by
  obtain ⟨M, hM, hall⟩ := ries_rep 509203 C509203 C509203_cov (fun c hc => (C509203_prop c hc).1)
    ries509203 b
  have hrep : ∀ t, repinteger b 509203 t = 509203 * S b t := by
    intro t
    have h := log_small hb
    rw [repinteger_eq _ _ _ (by rw [h, pow_one]; omega), h, pow_one]
  have hmono : StrictMono fun s => 509203 * S b (1 + M * s) := by
    intro s₁ s₂ h
    have : 1 + M * s₁ < 1 + M * s₂ := by
      have := Nat.mul_lt_mul_of_pos_left h hM; omega
    have := S_strictMono (x := b) (by omega) this
    simp only; omega
  refine Set.infinite_of_injective_forall_mem hmono.injective fun s => ?_
  exact ⟨509203, 1 + M * s, by norm_num, hb, by omega, (hrep _).symm, hall s⟩

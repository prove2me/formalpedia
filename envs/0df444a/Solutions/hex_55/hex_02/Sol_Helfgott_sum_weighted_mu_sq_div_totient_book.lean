-- Prove2me | solution 1 for Helfgott.sum_weighted_mu_sq_div_totient_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry Zhou
-- created : 2026-12-12T20:21:52.659245+00:00
-- url     : https://prove2.me/submissions/5ef51def-6f03-43d1-91a7-5a181a378e0f

-- Formalization by OpenAI Codex for Barry Zhou. SPDX-License-Identifier: Apache-2.0
-- Helfgott (5.51): elementary lower bound by inserting the primes 2 and 3
-- into a weighted harmonic sum, with seven rational certificates below 36.
import Mathlib

noncomputable section
namespace SieveWeight
open Finset

def ker (x : ℝ) (n : ℕ) := (1 + (n : ℝ) / x)⁻¹ * (1 / (n : ℝ))

def base (x : ℝ) := ∑ n ∈ Icc 1 ⌊x⌋₊, ker x n

def weighted (x : ℝ) :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter Squarefree,
    (1 + n / x)⁻¹ * (1 / Nat.totient n : ℝ)

def truncated (x : ℝ) := base x + (base (x/2) - base (x/4))/2 +
  (base (x/3) - base (x/9))/6 +
  (base (x/6) - base (x/12) - base (x/18) + base (x/36))/12

/-- Adding p removes the multiples of p² and multiplies the terms
divisible by p just once by p/(p-1). -/
def mult (p n : ℕ) : ℝ :=
  if p*p ∣ n then 0 else if p ∣ n then p / ((p : ℝ) - 1) else 1

def amp (s : Finset ℕ) (n : ℕ) := ∏ p ∈ s, mult p n

def mass (s : Finset ℕ) (x : ℝ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, amp s n * ker x n

variable {s : Finset ℕ} {p : ℕ} {x : ℝ}

lemma amp_nonneg (hs : ∀ q ∈ s, Nat.Prime q) (n : ℕ) : 0 ≤ amp s n := by
  refine prod_nonneg fun q hq => ?_
  have h1 : (1:ℝ) < q := by exact_mod_cast (hs q hq).one_lt
  unfold mult
  split_ifs <;> positivity

lemma mass_mono (hs : ∀ q ∈ s, Nat.Prime q) {y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    mass s x ≤ mass s y := by
  have hy := hx.trans_le h
  unfold mass
  refine (sum_le_sum (s := Icc 1 ⌊x⌋₊) (g := fun n => amp s n * ker y n) ?_).trans ?_
  · intro n _
    apply mul_le_mul_of_nonneg_left _ (amp_nonneg hs n)
    unfold ker
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← one_div, ← one_div (1+(n:ℝ)/y)]
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add le_rfl (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hx h))
  · refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro n hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨hl,hu.trans (Nat.floor_mono h)⟩
    · intro n _ _
      exact mul_nonneg (amp_nonneg hs n) (by unfold ker; positivity)

lemma amp_mul (hs : ∀ q ∈ s, Nat.Prime q) (hp : Nat.Prime p) (hps : p ∉ s) (n : ℕ) :
    amp s (p*n) = amp s n := by
  refine prod_congr rfl fun q hq => ?_
  have hc := (Nat.coprime_primes (hs q hq) hp).mpr (fun e => hps (e ▸ hq))
  have hcc := Nat.coprime_mul_iff_left.mpr ⟨hc,hc⟩
  simp only [mult, hcc.dvd_mul_left, hc.dvd_mul_left]

lemma mult_sum (s : Finset ℕ) (hx : 0 < x) {d : ℕ} (hd : 0 < d)
    (ha : ∀ n, amp s (d*n) = amp s n) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (if d ∣ n then amp s n * ker x n else 0) =
      mass s (x/d) / d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm (n : ℕ) : n ∈ Icc 1 ⌊x/d⌋₊ ↔ d*n ∈ Icc 1 ⌊x⌋₊ := by
    rw [mem_Icc, mem_Icc, Nat.le_floor_iff (by positivity : 0 ≤ x / d), Nat.le_floor_iff hx.le,
      Nat.cast_mul, le_div_iff₀ hd', mul_comm (n:ℝ)]
    have hpos : 1 ≤ n ↔ 1 ≤ d * n := by
      constructor
      · intro hn
        exact Nat.mul_pos hd hn
      · intro hdn
        by_contra! h
        rw [show n = 0 by omega, mul_zero] at hdn
        omega
    rw [hpos]
  rw [← sum_filter, mass, Finset.sum_div]
  symm
  refine sum_bij (fun n _ => d*n) ?_ ?_ ?_ ?_
  · exact fun n hn => mem_filter.mpr ⟨(hm n).mp hn, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Nat.mul_left_cancel hd he
  · intro m hm'
    obtain ⟨hmem,n,rfl⟩ := mem_filter.mp hm'
    exact ⟨n,(hm n).mpr hmem,rfl⟩
  · intro n hn
    rw [ha]
    unfold ker
    rw [Nat.cast_mul, div_div_eq_mul_div, mul_comm (n:ℝ) d]
    ring

lemma mult_diff (hp : p.Prime) (n : ℕ) (a : ℝ) :
    mult p n * a =
      a + (if p ∣ n then a else 0) / ((p:ℝ)-1) -
        p * (if p*p ∣ n then a else 0) / ((p:ℝ)-1) := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hd := (sub_pos.mpr h1).ne'
  by_cases h : p*p ∣ n
  · have h' : p ∣ n := dvd_trans (dvd_mul_right _ _) h
    simp only [mult, if_pos h, if_pos h']
    field_simp
    ring
  · simp only [mult, if_neg h]
    split <;> field_simp <;> ring

lemma mass_step (hs : ∀ q ∈ s, Nat.Prime q) (hp : p.Prime) (hps : p ∉ s) (hx : 0 < x) :
    mass (insert p s) x = mass s x +
      (mass s (x / p) - mass s (x / ((p:ℝ) * p))) / ((p:ℝ) * (p - (1:ℝ))) := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp' : 0 < (p:ℝ) := by linarith
  have hp2 : ∀ n, amp s (p * p * n) = amp s n := by
    intro n
    rw [mul_assoc, amp_mul hs hp hps, amp_mul hs hp hps]
  have hm (n) : amp (insert p s) n * ker x n =
      amp s n * ker x n + (if p ∣ n then amp s n * ker x n else 0) / ((p:ℝ)-1)
       - p * (if p*p ∣ n then amp s n * ker x n else 0) / ((p:ℝ)-1) := by
    rw [amp, prod_insert hps, mul_assoc]
    exact mult_diff hp n (amp s n * ker x n)
  unfold mass
  simp_rw [hm]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← mul_sum,
      mult_sum s hx hp.pos (amp_mul hs hp hps),
      mult_sum s hx (Nat.mul_pos hp.pos hp.pos) hp2, Nat.cast_mul]
  unfold mass
  have hd := (sub_pos.mpr h1).ne'
  field_simp
  ring

lemma mass_le_insert (hs : ∀ q ∈ s, Nat.Prime q) (hp : p.Prime) (hx : 0 < x) :
    mass s x ≤ mass (insert p s) x := by
  by_cases hps : p ∈ s
  · rw [insert_eq_of_mem hps]
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp' : 0 < (p:ℝ) := by linarith
  have hp2 : (p:ℝ) ≤ (p:ℝ)*p := by nlinarith
  rw [mass_step hs hp hps hx]
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr
    (mass_mono hs (by positivity) (div_le_div_of_nonneg_left hx.le hp' hp2))) (by positivity))


lemma mass_union (hs : ∀ q ∈ s, Nat.Prime q) (hx : 0 < x)
    (t : Finset ℕ) (ht : ∀ q ∈ t, Nat.Prime q) : mass s x ≤ mass (t ∪ s) x := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    have ht' (q) (hq : q ∈ t) := ht q (mem_insert_of_mem hq)
    have hu : ∀ q ∈ t ∪ s, Nat.Prime q := by
      intro q hq
      exact (mem_union.mp hq).elim (ht' q) (hs q)
    rw [insert_union]
    exact (ih ht').trans (mass_le_insert hu (ht p (mem_insert_self _ _)) hx)

def primesTo (x : ℝ) := (Icc 1 ⌊x⌋₊).filter Nat.Prime

lemma mem_all {n : ℕ} (hn : n ∈ Icc 1 ⌊x⌋₊) : n.primeFactors ⊆ primesTo x := by
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, (Nat.le_of_mem_primeFactors hq).trans
    (mem_Icc.mp hn).2⟩,hp⟩

lemma amp_eq {n : ℕ} (hn : n ∈ Icc 1 ⌊x⌋₊) (hsq : Squarefree n) :
    amp (primesTo x) n = (∏ p ∈ n.primeFactors, (1 - (p:ℝ)⁻¹))⁻¹ := by
  have hn' : 0 < n := (mem_Icc.mp hn).1
  have hu : amp (primesTo x) n = ∏ p ∈ n.primeFactors, mult p n := by
    symm
    refine prod_subset (mem_all hn) ?_
    intro p hp hp'
    have hnop : ¬ p ∣ n := fun hd => hp' (Nat.mem_primeFactors.mpr
      ⟨(mem_filter.mp hp).2,hd,hn'.ne'⟩)
    have hnop2 : ¬ p*p ∣ n := fun hd => hnop (dvd_trans (dvd_mul_right _ _) hd)
    simp [mult, hnop, hnop2]
  rw [hu, ← prod_inv_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have h1 : (1:ℝ) < p := by exact_mod_cast hp'.one_lt
  have h0 : 0 < (p:ℝ) := by linarith
  rw [mult, if_neg (Nat.squarefree_iff_prime_squarefree.mp hsq p hp'),
    if_pos (Nat.dvd_of_mem_primeFactors hp), ← inv_div,
    show (1 - (p:ℝ)⁻¹) = ((p:ℝ)-1)/p by field_simp]

lemma full_mass (x : ℝ) : mass (primesTo x) x = weighted x := by
  rw [weighted, sum_filter, mass]
  refine sum_congr rfl fun n hn => ?_
  by_cases hsq : Squarefree n
  · have ht := congrArg (fun z : ℚ => (z : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at ht
    rw [if_pos hsq, amp_eq hn hsq, ker, ht, one_div, one_div, mul_inv_rev]
    ring
  · rw [if_neg hsq]
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p,hp,hd⟩ := hsq
    have hn' : 0 < n := (mem_Icc.mp hn).1
    have hmem := mem_all hn (Nat.mem_primeFactors.mpr
      ⟨hp, dvd_trans (dvd_mul_right p p) hd, hn'.ne'⟩)
    have he : amp (primesTo x) n = 0 := prod_eq_zero hmem (by simp [mult, hd])
    rw [he, zero_mul]

lemma mass_two (hx : 0 < x) :
    mass {2} x = base x + (base (x/2) - base (x/4))/2 := by
  have h := mass_step (s := ∅) (by simp) Nat.prime_two (by simp) hx
  norm_num [mass,amp,base] at h ⊢
  exact h

lemma mass_three (hx : 0 < x) :
    mass {3,2} x = truncated x := by
  have h := mass_step (s := {2}) (by simp [Nat.prime_two]) Nat.prime_three (by decide) hx
  norm_num at h
  rw [h,mass_two hx,mass_two (by positivity),mass_two (by positivity)]
  unfold truncated
  simp only [div_div]
  norm_num
  <;> ring

lemma truncated_le (hx : 36 ≤ x) : truncated x ≤ weighted x := by
  have hx' : 0 < x := by linarith
  let s : Finset ℕ := {3,2}
  have hs : ∀ q ∈ s, Nat.Prime q := by simp [s, Nat.prime_three, Nat.prime_two]
  have ht : ∀ q ∈ primesTo x, Nat.Prime q := fun q hq => (mem_filter.mp hq).2
  have hsub : s ⊆ primesTo x := by
    intro p hp
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(hs p hp).pos, Nat.le_floor ?_⟩, hs p hp⟩
    simp only [s,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num <;> linarith
  have h := mass_union hs hx' _ ht
  rw [union_eq_left.mpr hsub,full_mass] at h
  rw [← mass_three hx']
  exact h

namespace Analytic

def rem (x : ℝ) := base x - Real.log x
def lo (n : ℕ) := rem n - 3 / (4 * (n : ℝ))
def hi (n : ℕ) := rem n - 1 / (2 * (n : ℝ))

lemma ker_eq {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    ker x n = 1 / (n : ℝ) - 1 / (x+n) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  unfold ker
  field_simp
  ring

lemma ker_last {n : ℕ} (hn : 1 ≤ n) : ker n n = 1 / (2 * (n : ℝ)) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  rw [ker_eq hp hn]
  field_simp
  ring

/-- On a fixed summation range the increase in the kernel sum is
at most the increase in the logarithm. -/
lemma rise_bound {k : ℕ} (hk : 1 ≤ k) {x y : ℝ} (hx : (k : ℝ) ≤ x) (hy : x ≤ y) :
    (∑ n ∈ Icc 1 k, ker y n) - (∑ n ∈ Icc 1 k, ker x n) ≤
      Real.log y - Real.log x := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have xp := hp.trans_le hx
  have yp := xp.trans_le hy
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _n ∈ Icc 1 k, (y-x) / ((k : ℝ) * y) := by
      refine sum_le_sum fun n hn => ?_
      have hn1 := (mem_Icc.mp hn).1
      rw [ker_eq yp hn1,ker_eq xp hn1]
      have hn0 : 0 ≤ (n : ℝ) := by positivity
      calc
        _ = (y-x) / ((x+n)*(y+n)) := by field_simp; ring
        _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hy) (by positivity)
          (mul_le_mul (by linarith) (by linarith) yp.le (by positivity))
    _ = (y-x) / y := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      have h := Real.log_le_sub_one_of_pos (div_pos xp yp)
      rw [Real.log_div xp.ne' yp.ne'] at h
      rw [sub_div, div_self yp.ne']
      linarith only [h]

lemma endpoint {x : ℝ} (hx : 1 ≤ x) :
    hi (⌊x⌋₊ + 1) ≤ rem x ∧ rem x ≤ rem ⌊x⌋₊ := by
  let k := ⌊x⌋₊
  have h1 : 1 ≤ k := (Nat.le_floor (by simpa : ((1:ℕ) : ℝ) ≤ x))
  have h2 : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h3 : x ≤ ((k+1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one x).le
  have ha := rise_bound h1 h2 h3
  have hb := rise_bound h1 (le_refl (k:ℝ)) h2
  change hi (k+1) ≤ rem x ∧ rem x ≤ rem k
  unfold hi rem base
  rw [Nat.floor_natCast, Nat.floor_natCast, sum_Icc_succ_top (show 1 ≤ k+1 by omega),
    ker_last (show 1 ≤ k+1 by omega)]
  change _ ≤ (∑ n ∈ Icc 1 k, ker x n) - Real.log x ∧
    (∑ n ∈ Icc 1 k, ker x n) - Real.log x ≤ _
  constructor <;> linarith only [ha,hb]

/-- The inner sum telescopes when the endpoint increases by one. -/
lemma step {k : ℕ} (hk : 1 ≤ k) :
    base (↑(k+1 : ℕ)) - base (k:ℝ) =
      3 / (2 * ((k:ℝ)+1)) - 1 / (2 * (k:ℝ) + 1) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hp' : 0 < ((k+1:ℕ):ℝ) := by positivity
  let f (n : ℕ) := 1 / ((k:ℝ) + (1 + n))
  have ht : (∑ n ∈ Icc 1 k, (ker (↑(k+1:ℕ)) n - ker (k:ℝ) n)) = f 0 - f k := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel,
      ← sum_range_sub' f]
    refine sum_congr rfl fun n hn => ?_
    rw [ker_eq hp' (by omega), ker_eq hp (by omega)]
    unfold f
    push_cast
    ring
  unfold base
  rw [Nat.floor_natCast, Nat.floor_natCast, sum_Icc_succ_top (show 1 ≤ k+1 by omega),
    ker_last (show 1 ≤ k+1 by omega), add_sub_right_comm, ← sum_sub_distrib, ht]
  unfold f
  push_cast
  rw [show (k:ℝ) + (1+k) = 2*k + 1 by ring]
  field_simp
  ring

/-- The first term of the odd logarithm series and its geometric tail. -/
lemma log_step {x : ℝ} (hx : 0 < x) :
    2/(2*x+1) ≤ Real.log (x+1) - Real.log x ∧
    Real.log (x+1) - Real.log x ≤ (1/x + 1/(x+1))/2 := by
  let t := 1/(2*x+1)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := by
    unfold t
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hl := Real.sum_range_le_log_div ht.le ht1 1
  have hu := Real.sum_range_sub_log_div_le (by rwa [abs_of_pos ht] : |t| < 1) 1
  have e : (1+t)/(1-t) = (x+1)/x := by
    have hne := sub_pos.mpr ht1
    rw [div_eq_div_iff hne.ne' hx.ne']
    unfold t
    field_simp
    ring
  rw [e, Real.log_div (by positivity) hx.ne'] at hl hu
  rw [abs_of_pos ht] at hu
  norm_num at hl hu
  have ht2 : 0 < 1-t^2 := by nlinarith
  have hc : 2 * (t + t^3/(1-t^2)) = (1/x + 1/(x+1))/2 := by
    have hq : t + t^3/(1-t^2) = t/(1-t^2) := by field_simp; ring
    rw [hq, ← mul_div_assoc, div_eq_div_iff ht2.ne' (by norm_num)]
    unfold t
    field_simp
    ring
  constructor
  · unfold t at hl
    rw [show 2/(2*x+1) = 2*(1/(2*x+1)) by ring]
    linarith only [hl]
  · linarith only [(abs_le.mp hu).2, hc]

lemma monotone : MonotoneOn lo {k | 1 ≤ k} := by
  apply monotoneOn_nat_Ici_of_le_succ
  intro k hk
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have h := step hk
  have hlog := (log_step hp).2
  have he : (1/(k:ℝ) + 1/(k+1))/2 - (3 / (2 * ((k:ℝ)+1)) - 1 / (2 * (k:ℝ) + 1))
      ≤ 3/(4*(k:ℝ)) - 3/(4*((k:ℝ)+1)) := by
    field_simp
    nlinarith
  unfold lo rem
  push_cast at h ⊢
  linarith only [h,hlog,he]

lemma antitone : AntitoneOn hi {k | 1 ≤ k} := by
  apply antitoneOn_nat_Ici_of_succ_le
  intro k hk
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h := step hk
  have hlog := (log_step hp).1
  have he : 1/(2*(k:ℝ)) - 1/(2*((k:ℝ)+1))
      ≤ 2/(2*(k:ℝ)+1) - (3 / (2 * ((k:ℝ)+1)) - 1 / (2 * (k:ℝ) + 1)) := by
    field_simp
    nlinarith
  unfold hi rem
  push_cast at h ⊢
  linarith only [h,hlog,he]

lemma lo_hi {n : ℕ} (hn : 1 ≤ n) : lo n ≤ hi n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  unfold lo hi
  apply sub_le_sub_left
  field_simp
  norm_num

/-- Compare at a common integer, without estimating the limiting constant. -/
lemma diff {x y : ℝ} {n : ℕ} (hx : 1 ≤ x) (hn : 1 ≤ n) (hy : (n:ℝ) ≤ y) :
    Real.log x - Real.log y - 3/(4*(n:ℝ)) ≤ base x - base y := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hy1 : 1 ≤ y := le_trans (by exact_mod_cast hn) hy
  have hny : n ≤ ⌊y⌋₊ := Nat.le_floor hy
  have hy' := hn.trans hny
  let m := max (⌊x⌋₊+1) ⌊y⌋₊
  have hx' : 1 ≤ ⌊x⌋₊ + 1 := by omega
  have hxm : ⌊x⌋₊+1 ≤ m := le_max_left _ _
  have hym : ⌊y⌋₊ ≤ m := le_max_right _ _
  have hm := hx'.trans hxm
  have he : lo ⌊y⌋₊ ≤ rem x := calc
    _ ≤ lo m := monotone hy' hm hym
    _ ≤ hi m := lo_hi hm
    _ ≤ hi (⌊x⌋₊+1) := antitone hx' hm hxm
    _ ≤ _ := (endpoint hx).1
  have hc : 3/(4*(⌊y⌋₊:ℝ)) ≤ 3/(4*(n:ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hny) (by norm_num))
  have hey := (endpoint hy1).2
  unfold lo rem at he
  unfold rem at hey
  linarith only [he,hey,hc]

lemma anchor {x : ℝ} (hx : 36 ≤ x) : Real.log x - 0.134 ≤ base x := by
  have hn : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hk : 3 ≤ ⌊x⌋₊ + 1 := by omega
  have hk1 : 1 ≤ ⌊x⌋₊ + 1 := by omega
  have e : lo 3 ≤ rem x := calc
    _ ≤ lo (⌊x⌋₊+1) := monotone (by change 1 ≤ (3:ℕ); decide) hk1 hk
    _ ≤ hi (⌊x⌋₊+1) := lo_hi hk1
    _ ≤ _ := (endpoint (by linarith : 1 ≤ x)).1
  have eb : base 3 = 73/60 := by
    unfold base
    rw [show ⌊(3:ℝ)⌋₊ = 3 by norm_num, show Icc 1 (3:ℕ) = {1,2,3} by decide]
    norm_num [ker]
  unfold lo rem at e
  push_cast at e
  linarith only [eb,e,Real.log_three_lt_d9]

end Analytic

lemma large_bound {x : ℝ} (hx : 36 ≤ x) : Real.log x + 0.25068 ≤ truncated x := by
  have hp : 0 < x := by linarith
  have hb := Analytic.anchor hx
  have h2 := Analytic.diff (by linarith : 1 ≤ x/2) (by decide : 1 ≤ (9:ℕ))
    (by push_cast; linarith : ((9:ℕ):ℝ) ≤ x/4)
  have h3 := Analytic.diff (by linarith : 1 ≤ x/3) (by decide : 1 ≤ (4:ℕ))
    (by push_cast; linarith : ((4:ℕ):ℝ) ≤ x/9)
  have h6 := Analytic.diff (by linarith : 1 ≤ x/6) (by decide : 1 ≤ (3:ℕ))
    (by push_cast; linarith : ((3:ℕ):ℝ) ≤ x/12)
  have h36 := Analytic.diff (by linarith : 1 ≤ x/36) (by decide : 1 ≤ (2:ℕ))
    (by push_cast; linarith : ((2:ℕ):ℝ) ≤ x/18)
  have l2 : Real.log (x/2) - Real.log (x/4) = Real.log 2 := by
    rw [← Real.log_div (by positivity) (by positivity), show x/2/(x/4) = 2 by field_simp; norm_num]
  have l3 : Real.log (x/3) - Real.log (x/9) = Real.log 3 := by
    rw [← Real.log_div (by positivity) (by positivity), show x/3/(x/9) = 3 by field_simp; norm_num]
  have l6 : Real.log (x/6) - Real.log (x/12) = Real.log 2 := by
    rw [← Real.log_div (by positivity) (by positivity), show x/6/(x/12) = 2 by field_simp; norm_num]
  have l36 : Real.log (x/36) - Real.log (x/18) = -Real.log 2 := by
    rw [← neg_sub, ← Real.log_div (by positivity) (by positivity),
      show x/18/(x/36) = 2 by field_simp; norm_num]
  rw [l2] at h2
  rw [l3] at h3
  rw [l6] at h6
  rw [l36] at h36
  push_cast at h2 h3 h6 h36
  unfold truncated
  linarith only [hb,h2,h3,h6,h36,Real.log_two_gt_d9,Real.log_three_gt_d9]

-- For k ≤ x ≤ b, retain only the terms n ≤ k. Each rational summand
-- lies above its chord, whose slope is n / ((k+n)(b+n) φ(n)).
private lemma mu_chord {k x b t m : ℝ}
    (hk : 0 < k) (hkx : k ≤ x) (hxb : x ≤ b) (ht : 0 ≤ t) (hm : 0 < m) :
    b / (b + t) / m - (b - x) * (t / ((k + t) * (b + t)) / m) ≤
      (1 + t / x)⁻¹ * (1 / m) := by
  have hx := hk.trans_le hkx
  have hb := hx.trans_le hxb
  have he : (1 + t / x)⁻¹ * (1 / m) =
      b / (b + t) / m - (b - x) * (t / ((x + t) * (b + t)) / m) := by
    field_simp
    ring
  rw [he]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hxb)) _
  refine div_le_div_of_nonneg_right ?_ hm.le
  exact div_le_div_of_nonneg_left ht (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

-- The two rational checks bound the slope by 1/b and the value at b
-- from below by a certified upper bound for log b plus the target margin.
private def mu_cert (k b : ℕ) (u : ℚ) : Prop :=
  (∑ n ∈ (Icc 1 k).filter Squarefree,
    (n : ℚ) / (((k : ℚ) + n) * (b + (n : ℚ))) / Nat.totient n) ≤ 1 / (b : ℚ) ∧
  u + 0.25068 ≤ ∑ n ∈ (Icc 1 k).filter Squarefree,
    (b : ℚ) / ((b : ℚ) + n) / Nat.totient n

private lemma mu_interval {x : ℝ} (k b : ℕ) (u : ℚ)
    (hk : 0 < k) (hkx : k ≤ x) (hxb : x ≤ b)
    (hl : Real.log b ≤ (u : ℝ)) (hc : mu_cert k b u) :
    Real.log x + 0.25068 ≤ weighted x := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hx := hk'.trans_le hkx
  have hb := hx.trans_le hxb
  have hSlope := Rat.cast_le (K := ℝ) |>.mpr hc.1
  have hValue := Rat.cast_le (K := ℝ) |>.mpr hc.2
  push_cast at hSlope hValue
  have hChord :
      (∑ n ∈ (Icc 1 k).filter Squarefree,
        (b : ℝ) / ((b : ℝ) + n) / Nat.totient n) -
        (b - x) * (∑ n ∈ (Icc 1 k).filter Squarefree,
          (n : ℝ) / (((k : ℝ) + n) * (b + (n : ℝ))) / Nat.totient n) ≤ weighted x := by
    rw [mul_sum, ← sum_sub_distrib]
    unfold weighted
    have hs : (Icc 1 k).filter Squarefree ⊆ (Icc 1 ⌊x⌋₊).filter Squarefree := by
      refine filter_subset_filter _ ?_
      exact Icc_subset_Icc_right (Nat.le_floor hkx)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity))
    refine sum_le_sum (fun n hn => mu_chord hk' hkx hxb (Nat.cast_nonneg _) ?_)
    exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp (mem_filter.mp hn).1).1
  have ht := Real.log_le_sub_one_of_pos (div_pos hx hb)
  rw [Real.log_div hx.ne' hb.ne'] at ht
  have hDiff := mul_le_mul_of_nonneg_left hSlope (sub_nonneg.mpr hxb)
  have hid : ((b : ℝ) - x) * (1 / b) = 1 - x / b := by field_simp
  linarith only [hChord, hValue, hl, ht, hDiff, hid]

set_option maxRecDepth 1600 in
set_option maxHeartbeats 2400000 in
lemma small_bound {x : ℝ} (hx : 2 ≤ x) (hu : x < 36) :
    Real.log x + 0.25068 ≤ weighted x := by
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  rcases le_total x 3 with h | h3x
  · apply mu_interval 2 3 1.09862 (by decide) (by simpa using hx) (by simpa using h)
    · norm_num; linarith only [h3]
    · unfold mu_cert; decide +kernel
  rcases le_total x 5 with h | h5x
  · apply mu_interval 3 5 1.609438 (by decide) (by simpa using h3x) (by simpa using h)
    · norm_num; linarith only [h5]
    · unfold mu_cert; decide +kernel
  rcases le_total x 6 with h | h6x
  · apply mu_interval 5 6 1.792 (by decide) (by simpa using h5x) (by simpa using h)
    · norm_num; linarith only [h2, h3, h6]
    · unfold mu_cert; decide +kernel
  rcases le_total x 10 with h | h10x
  · apply mu_interval 6 10 2.303 (by decide) (by simpa using h6x) (by simpa using h)
    · norm_num
      rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith only [h2, h5]
    · unfold mu_cert; decide +kernel
  rcases le_total x 16 with h | h16x
  · apply mu_interval 10 16 2.773 (by decide) (by simpa using h10x) (by simpa using h)
    · norm_num
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
      linarith only [h2]
    · unfold mu_cert; decide +kernel
  rcases le_total x 21 with h | h21x
  · apply mu_interval 16 21 3.179 (by decide) (by simpa using h16x) (by simpa using h)
    · norm_num
      refine (Real.log_le_log (by norm_num : (0 : ℝ) < 21) (by norm_num : (21 : ℝ) ≤ 24)).trans ?_
      rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
      linarith only [h2, h3]
    · unfold mu_cert; decide +kernel
  apply mu_interval 21 36 3.584 (by decide) (by simpa using h21x) (by simpa using hu.le)
  · norm_num
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith only [h2, h3, h6]
  · unfold mu_cert; decide +kernel

end SieveWeight
end

open Finset
theorem solution {R : ℝ} (hR : 2 ≤ R) :
    Real.log R + 0.25068 ≤ ∑ r ∈ (Icc 1 ⌊R⌋₊).filter Squarefree,
      (1 + r / R)⁻¹ * (1 / Nat.totient r : ℝ) := by
  rcases lt_or_ge R 36 with h | h
  · exact SieveWeight.small_bound hR h
  · exact (SieveWeight.large_bound h).trans (SieveWeight.truncated_le h)

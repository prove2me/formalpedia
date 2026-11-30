-- Prove2me | solution 1 for GRH.coprime_reciprocal_transfer_preserves_every_logarithmic_order
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T07:53:00.590914+00:00
-- url     : https://prove2.me/submissions/5f01aaf5-6892-4295-91aa-2d2ae101ebed

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments
import Theorems.hex_28.hex_f8.Thm_Helfgott_moebius_reciprocal_el_marraki_bound
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology GRH.LogarithmicMoebius MeasureTheory
open GRH.LogMoments
open scoped Classical Interval

private noncomputable def harm (q U : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 U, if n.Coprime q then (ArithmeticFunction.moebius n : ℝ)/n else 0
private noncomputable def mert (U : ℕ) : ℝ := ∑ n ∈ Icc 1 U, (ArithmeticFunction.moebius n : ℝ)

private theorem scaleOne (n : ℕ) : 1 ≤ scale n := by
  unfold scale
  linarith [Real.log_nonneg (by simp : (1:ℝ) ≤ (n:ℝ)+1)]

private theorem radiusOne (n : ℕ) : 1 ≤ radius n := by
  simpa [radius] using Real.sqrt_le_sqrt (scaleOne n)

private theorem rpos (n : ℕ) : 0 < radius n := lt_of_lt_of_le zero_lt_one (radiusOne n)

private theorem rsq (n : ℕ) : radius n ^ 2 = scale n := Real.sq_sqrt (zero_le_one.trans (scaleOne n))

private theorem powerRoot (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 0 < n →
    radius n ^ k ≤ A * Real.sqrt n := by
  refine ⟨Real.sqrt (2 * Real.exp 1 * (k.factorial:ℝ)), Real.sqrt_nonneg _, ?_⟩
  intro n hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have e := Real.pow_div_factorial_le_exp (scale n) (zero_le_one.trans (scaleOne n)) k
  have fpos : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  have e' := (div_le_iff₀ fpos).mp e
  have ep : Real.exp (scale n) = Real.exp 1 * ((n:ℝ)+1) := by
    rw [scale,Real.exp_add,Real.exp_log (by positivity)]
  rw [ep] at e'
  have upper : (radius n ^ k)^2 ≤ (2 * Real.exp 1 * (k.factorial:ℝ)) * n := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul, rsq]
    exact e'.trans (by nlinarith only [mul_nonneg (mul_nonneg (Real.exp_pos 1).le fpos.le) (sub_nonneg.mpr n1)])
  have h := Real.sqrt_le_sqrt upper
  rw [Real.sqrt_sq (pow_nonneg (rpos n).le _),Real.sqrt_mul (by positivity)] at h
  exact h

private theorem radiusCmp {n m : ℕ} (h : (n:ℝ)+1 ≤ 2*((m:ℝ)+1)^2) :
    radius n ≤ 2*radius m := by
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at l
  have sc : scale n ≤ 2 * scale m := by
    unfold scale
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith only [rsq n,rsq m,sc,rpos n,rpos m,scaleOne m]

private theorem radiusMono {m n : ℕ} (h : m ≤ n) : radius m ≤ radius n := by
  apply Real.sqrt_le_sqrt
  exact add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)) 1

private theorem base (k : ℕ) (red : reduced k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, |harm 1 N| * radius N ^ k ≤ D := by
  obtain ⟨C,hC,hm⟩ := red
  obtain ⟨A,hA,hA'⟩ := powerRoot k
  obtain ⟨B,hB,hB'⟩ := powerRoot (k+2)
  have hs (n : ℕ) : |mert n| * radius n^k ≤ C*(n:ℝ) := by
    have e : residue ((1 : (ZMod 1)ˣ) : ZMod 1) n = mert n := by
      unfold residue mert
      rw [show Icc 1 n = Ioc 0 n by ext k; simp; omega]
      apply sum_congr rfl
      intro k _
      exact if_pos (Subsingleton.elim ..)
    simpa only [e] using (hm 1 1 n)
  have ht (n : ℕ) : |mert n| ≤ (n:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ) := sum_le_sum (fun k _ => by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=k)))
      _ = _ := by simp
  let f := fun t : ℝ => |mert ⌊t⌋₊|/t
  have measurable_f : Measurable f :=
    (continuous_abs.measurable.comp ((measurable_of_countable mert).comp Nat.measurable_floor)).div measurable_id
  have fsmall (t : ℝ) (ht1 : 1 ≤ t) : f t ≤ 1 := (div_le_one₀ (by linarith)).mpr
    ((ht _).trans (Nat.floor_le (by linarith)))
  have hInt (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    apply IntegrableOn.of_bound measure_Ioc_lt_top measurable_f.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht'
    have h := ha.trans ht'.1.le
    have hpos : 0 ≤ f t := div_nonneg (abs_nonneg _) (by linarith)
    simpa only [Real.norm_eq_abs,abs_of_nonneg hpos] using fsmall t h
  refine ⟨C+A+2^k*C+B, by positivity, fun N => ?_⟩
  by_cases hz : N=0
  · subst N
    simp only [harm,Icc_eq_empty_of_lt (by decide : 0<1),sum_empty,abs_zero,zero_mul]
    positivity
  let x : ℝ := N
  let r := Real.sqrt x
  have hx : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
  have hx0 : 0 < x := by linarith
  have hr1 : 1 ≤ r := by simpa [r] using Real.sqrt_le_sqrt hx
  have hr : 0 < r := by linarith
  have hr2 : r^2=x := Real.sq_sqrt hx0.le
  have hrx : r ≤ x := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  let L := radius N^k
  have hL : 0 < L := pow_pos (rpos N) k
  have hN := Nat.pos_of_ne_zero hz
  have fsaved (t : ℝ) (ht : r ≤ t) : f t * L ≤ 2^k*C := by
    have ht0 := hr.trans_le ht
    have m := Nat.lt_floor_add_one t
    have rc : radius N ≤ 2*radius ⌊t⌋₊ := by
      apply radiusCmp
      change x+1 ≤ _
      have u : r ≤ (⌊t⌋₊:ℝ)+1 := ht.trans m.le
      nlinarith only [sq_le_sq' (by linarith only [hr,u] : -((⌊t⌋₊:ℝ)+1) ≤ r) u,hr2,
        sq_nonneg ((⌊t⌋₊:ℝ)),Nat.cast_nonneg (α:=ℝ) ⌊t⌋₊]
    have lp := pow_le_pow_left₀ (rpos N).le rc k
    rw [mul_pow] at lp
    dsimp [f]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ ht0).mpr
    have c := (hs ⌊t⌋₊).trans (mul_le_mul_of_nonneg_left (Nat.floor_le ht0.le) hC)
    exact (mul_le_mul_of_nonneg_left lp (abs_nonneg _)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ)≤2^k)])
  have i1 : (∫ t in (1:ℝ)..r, f t) ≤ r := by
    have e := intervalIntegral.integral_mono_on hr1 (hInt 1 r le_rfl hr1)
      (intervalIntegrable_const (c:=(1:ℝ))) (fun t ht' => fsmall t ht'.1)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at e
    exact e.trans (by linarith)
  have i2 : (∫ t in r..x, f t) ≤ x*(2^k*C/L) := by
    have e := intervalIntegral.integral_mono_on hrx (hInt r x hr1 hrx)
      (intervalIntegrable_const (c:=2^k*C/L)) (fun t ht => (le_div_iff₀ hL).mpr (fsaved t ht.1))
    rw [intervalIntegral.integral_const,smul_eq_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have inte : (∫ t in (1:ℝ)..x, f t) ≤ r+x*(2^k*C/L) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt 1 r le_rfl hr1) (hInt r x hr1 hrx)]
    exact add_le_add i1 i2
  have boundInt : (∫ t in (1:ℝ)..x, f t)/x*L ≤ A+2^k*C := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hx0).mpr
    have small : r*L ≤ A*x := by
      have h := mul_le_mul_of_nonneg_left (hA' N hN) hr.le
      change r*L ≤ r*(A*r) at h
      nlinarith only [h,congrArg (A*·) hr2]
    have cc : 2^k*C/L*L=2^k*C := div_mul_cancel₀ _ hL.ne'
    exact (mul_le_mul_of_nonneg_right inte hL.le).trans (by
      nlinarith only [small,congrArg (x*·) cc])
  have boundLog : Real.log x/x*L ≤ B := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hx0).mpr
    have ll : Real.log x ≤ scale N := by
      unfold scale
      have hh := Real.log_le_log hx0 (show x ≤ (N:ℝ)+1 by dsimp [x];linarith)
      linarith
    calc
      _ ≤ scale N * radius N^k := mul_le_mul_of_nonneg_right ll hL.le
      _ = radius N^(k+2) := by rw [pow_add,rsq];ring
      _ ≤ B*r := hB' N hN
      _ ≤ B*x := mul_le_mul_of_nonneg_left hrx hB
  have boundM : |mert N|/x*L ≤ C := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hx0).mpr (hs N)
  have e := Helfgott.moebius_reciprocal_el_marraki_bound x hx
  have hf : ⌊x⌋₊=N := Nat.floor_natCast N
  rw [hf] at e
  have eh : harm 1 N=∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℝ)/n := by simp [harm]
  rw [eh]
  change |∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℝ)/n| ≤
    |mert N|/x+(∫ t in (1:ℝ)..x, f t)/x+Real.log x/x at e
  exact (mul_le_mul_of_nonneg_right e hL.le).trans (by dsimp only [L] at *;linarith only [boundM,boundInt,boundLog])

/- The prime-multiple reindexing and Möbius factorization are from the verified
prime-square identity https://prove2.me/submissions/ee3f3cdf-1dd7-484d-9427-d6451ad0a244 . -/
private theorem sumMultiples {R : Type*} [AddCommMonoid R] (p N : ℕ) (hp : 0 < p) (f : ℕ → R) :
    (∑ k ∈ (range (N+1)).filter (fun k => p ∣ k), f k) =
      ∑ k ∈ range (N/p+1), f (p*k) := by
  refine sum_nbij' (i:=fun k => k/p) (j:=fun k => p*k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1))))
  · intro k hk
    have h := (Nat.le_div_iff_mul_le hp).mp (Nat.lt_succ_iff.mp (mem_range.mp hk))
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by simpa only [mul_comm] using h)),
      dvd_mul_right ..⟩
  · intro k hk
    exact Nat.mul_div_cancel' (mem_filter.mp hk).2
  · intro k _
    exact Nat.mul_div_cancel_left k hp
  · intro k hk
    rw [Nat.mul_div_cancel' (mem_filter.mp hk).2]

private theorem primeMu (p n : ℕ) (hp : p.Prime) :
    ArithmeticFunction.moebius (p*n) = if p ∣ n then 0 else -ArithmeticFunction.moebius n := by
  by_cases h : p ∣ n
  · rw [if_pos h]
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro hs
    exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (Nat.mul_dvd_mul_left p h)
  · rw [if_neg h, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (hp.coprime_iff_not_dvd.mpr h), ArithmeticFunction.moebius_apply_prime hp,neg_one_mul]

private theorem primeStep (p q U : ℕ) (hp : p.Prime) :
    |harm (p*q) U| ≤ |harm q U|+|harm (p*q) (U/p)|/(p:ℝ) := by
  classical
  by_cases hq : p ∣ q
  · have eq (n : ℕ) : n.Coprime (p*q) ↔ n.Coprime q :=
      ⟨fun h => (Nat.coprime_mul_iff_right.mp h).2,fun h => Nat.coprime_mul_iff_right.mpr
        ⟨h.coprime_dvd_right hq,h⟩⟩
    have e : harm (p*q) U = harm q U := by simp only [harm,eq]
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  let f := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)/n
  let g := fun n : ℕ => if n.Coprime q then f n else 0
  have pref (d V : ℕ) : harm d V = ∑ n ∈ range (V+1), if n.Coprime d then f n else 0 := by
    have hi : range (V+1)=insert 0 (Icc 1 V) := by ext n;simp;omega
    rw [hi,sum_insert (by simp)]
    simp [f,harm]
  have eqp (k : ℕ) : k.Coprime p ↔ ¬p ∣ k := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
  have skip (k : ℕ) : (if ¬p ∣ k then g k else 0) = if k.Coprime (p*q) then f k else 0 := by
    simp only [Nat.coprime_mul_iff_right,eqp]
    by_cases hd : p ∣ k <;> simp [g,hd]
  have ev (k : ℕ) : g (p*k) = -(if k.Coprime (p*q) then f k else 0)/(p:ℝ) := by
    have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr hq
    dsimp only [g,f]
    rw [primeMu p k hp]
    by_cases hk : k.Coprime q
    · have left := Nat.coprime_mul_iff_left.mpr ⟨hc,hk⟩
      rw [if_pos left]
      by_cases hd : p ∣ k
      · have right : ¬k.Coprime (p*q) := fun h => (eqp k).mp (Nat.coprime_mul_iff_right.mp h).1 hd
        simp only [if_pos hd,if_neg right,Int.cast_zero,zero_div,neg_zero]
      · have right := Nat.coprime_mul_iff_right.mpr ⟨(eqp k).mpr hd,hk⟩
        rw [if_pos right,if_neg hd,Int.cast_neg,Nat.cast_mul]
        ring
    · have left : ¬(p*k).Coprime q := fun h => hk (Nat.coprime_mul_iff_left.mp h).2
      have right : ¬k.Coprime (p*q) := fun h => hk (Nat.coprime_mul_iff_right.mp h).2
      simp only [if_neg left,if_neg right,neg_zero,zero_div]
  have sum := sum_filter_add_sum_filter_not (range (U+1)) (fun n => p ∣ n) g
  rw [sumMultiples p U hp.pos] at sum
  simp_rw [ev] at sum
  rw [← sum_div,sum_neg_distrib,sum_filter] at sum
  simp_rw [skip] at sum
  rw [← pref (p*q) (U/p),← pref (p*q) U] at sum
  change _=∑ n ∈ range (U+1), if n.Coprime q then f n else 0 at sum
  rw [← pref q U] at sum
  rw [neg_div] at sum
  have recurrence : harm (p*q) U=harm q U+harm (p*q) (U/p)/(p:ℝ) := by linarith only [sum]
  rw [recurrence]
  simpa only [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)] using
    abs_add_le (harm q U) (harm (p*q) (U/p)/(p:ℝ))

private def weight (q : ℕ) : ℝ := (if 2 ∣ q then 4 else 1) * (if 3 ∣ q then 4 else 1)

private theorem weightBounds (q : ℕ) : 1 ≤ weight q ∧ weight q ≤ 16 := by
  unfold weight
  split_ifs <;> norm_num

private theorem factorMono (l p q : ℕ) :
    (if l ∣ q then (4:ℝ) else 1) ≤ (if l ∣ p*q then 4 else 1) := by
  by_cases h : l ∣ q
  · simp [h,dvd_mul_of_dvd_right h p]
  · simp only [if_neg h]
    split_ifs <;> norm_num

private theorem weightMono (p q : ℕ) : weight q ≤ weight (p*q) := by
  apply mul_le_mul (factorMono 2 p q) (factorMono 3 p q) <;> split_ifs <;> norm_num

private theorem gain (p d : ℕ) (hp : p.Prime) (nd : ¬p ∣ d) :
    weight d + weight (p*d) ≤ weight (p*d)*Real.sqrt p := by
  have rt : (5/4:ℝ) ≤ Real.sqrt p := by
    have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith only [h,Real.sqrt_nonneg (p:ℝ),Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p)]
  have small (four : 4*weight d ≤ weight (p*d)) :
      weight d+weight (p*d) ≤ weight (p*d)*Real.sqrt p := by
    linarith only [four,mul_le_mul_of_nonneg_left rt (zero_le_one.trans (weightBounds (p*d)).1)]
  by_cases two : p=2
  · subst p
    apply small
    have oth := factorMono 3 2 d
    simp only [weight,nd,if_false,dvd_mul_right,if_true,one_mul]
    linarith only [oth]
  by_cases three : p=3
  · subst p
    apply small
    have oth := factorMono 2 3 d
    simp only [weight,nd,if_false,dvd_mul_right,if_true,mul_one]
    linarith only [oth]
  have lb : (4:ℝ) ≤ p := by exact_mod_cast (by have := hp.two_le;omega : 4≤p)
  have r2 : (2:ℝ) ≤ Real.sqrt p := by
    nlinarith only [lb,Real.sqrt_nonneg (p:ℝ),Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p)]
  linarith only [weightMono p d,mul_le_mul_of_nonneg_left r2 (zero_le_one.trans (weightBounds (p*d)).1)]

private noncomputable def width (k : ℕ) : ℝ := 2*((k:ℝ)+1)
private noncomputable def V (k U : ℕ) : ℝ := width k + radius U

private theorem vpos (k U : ℕ) : 0 < V k U := by
  unfold V width
  linarith [rpos U,Nat.cast_nonneg (α:=ℝ) k]

private theorem scaleShift (k p U : ℕ) (hp : p.Prime) :
    V k U ^ k ≤ Real.sqrt p * V k (U/p)^k := by
  have hpp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have lp : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hU : scale U ≤ scale (U/p)+Real.log p := by
    have hh := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self (U/p))
    have e : (U:ℝ)+1 ≤ (((U/p : ℕ):ℝ)+1)*(p:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hh
    have hl := Real.log_le_log (by positivity) e
    rw [Real.log_mul (by positivity) hpp.ne'] at hl
    unfold scale
    linarith
  have rad : radius U ≤ radius (U/p)+Real.log p := by
    nlinarith only [rsq U,rsq (U/p),hU,radiusOne (U/p),rpos U,lp,sq_nonneg (Real.log (p:ℝ)),
      mul_nonneg lp (sub_nonneg.mpr (radiusOne (U/p)))]
  let A := width k
  have ap : 0<A := by dsimp [A,width];positivity
  let z := Real.log p/A
  have zp : 0≤z := div_nonneg lp ap.le
  have wz : V k U ≤ (1+z)*V k (U/p) := by
    have eq : z*A=Real.log p := div_mul_cancel₀ _ ap.ne'
    dsimp only [V]
    change A+radius U ≤ (1+z)*(A+radius (U/p))
    nlinarith only [rad,eq,mul_nonneg zp (rpos (U/p)).le]
  have expbound : (1+z)^k ≤ Real.sqrt p := by
    have cmp : (1+z)^k ≤ (Real.exp z)^k :=
      pow_le_pow_left₀ (by linarith) (by linarith only [Real.add_one_le_exp z]) k
    rw [← Real.exp_nat_mul] at cmp
    have exp2 : 2*((k:ℝ)*z) ≤ Real.log p := by
      have eq : z*A=Real.log p := div_mul_cancel₀ _ ap.ne'
      dsimp only [A,width] at eq
      nlinarith only [eq,zp]
    have pp := Real.exp_le_exp.mpr exp2
    rw [two_mul,Real.exp_add,Real.exp_log hpp] at pp
    exact cmp.trans (by nlinarith only [pp,Real.sqrt_nonneg (p:ℝ),Real.sq_sqrt hpp.le,Real.exp_pos ((k:ℝ)*z)])
  have hh := pow_le_pow_left₀ (vpos k U).le wz k
  rw [mul_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right expbound (pow_nonneg (vpos ..).le _))

private theorem allQ (k : ℕ) (K : ℝ) (hK : 0≤K) (baseCase : ∀ U : ℕ, |harm 1 U| * V k U ^ k ≤ K)
    (q : ℕ) (hq : 0<q) : ∀ U : ℕ, |harm q U| * V k U ^ k ≤ K*weight q*Real.sqrt q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h1 : q=1
    · subst q
      simpa [weight] using baseCase
    obtain ⟨p,hp,d,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hd : 0<d := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
    have lt : d<p*d := by simpa only [one_mul] using (Nat.mul_lt_mul_right hd).mpr hp.one_lt
    have hb := ih d lt hd
    by_cases divides : p ∣ d
    · have he (n : ℕ) : n.Coprime (p*d) ↔ n.Coprime d :=
        ⟨fun h => (Nat.coprime_mul_iff_right.mp h).2,fun h => Nat.coprime_mul_iff_right.mpr ⟨h.coprime_dvd_right divides,h⟩⟩
      intro U
      have eq : harm (p*d) U = harm d U := by simp only [harm,he]
      rw [eq]
      exact (hb U).trans (mul_le_mul (mul_le_mul_of_nonneg_left (weightMono p d) hK)
        (Real.sqrt_le_sqrt (by exact_mod_cast lt.le)) (Real.sqrt_nonneg _)
        (mul_nonneg hK (zero_le_one.trans (weightBounds _).1)))
    · intro U
      induction U using Nat.strong_induction_on with
      | h U ihU =>
        by_cases zero : U=0
        · subst U
          simp only [harm,Icc_eq_empty_of_lt (by decide : 0<1),sum_empty,abs_zero,zero_mul]
          exact mul_nonneg (mul_nonneg hK (zero_le_one.trans (weightBounds _).1)) (Real.sqrt_nonneg _)
        have small := ihU (U/p) (Nat.div_lt_self (Nat.pos_of_ne_zero zero) hp.one_lt)
        have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
        have shrink : |harm (p*d) (U/p)| *V k U ^ k / p ≤ K*weight (p*d)*Real.sqrt d := by
          apply (div_le_iff₀ hp0).mpr
          have h := mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg (p:ℝ))
          rw [Nat.cast_mul,Real.sqrt_mul hp0.le] at h
          have sq := Real.sq_sqrt hp0.le
          exact (mul_le_mul_of_nonneg_left (scaleShift k p U hp) (abs_nonneg _)).trans (by
            nlinarith only [h,congrArg (fun z : ℝ => K*weight (p*d)*Real.sqrt d*z) sq])
        have step := mul_le_mul_of_nonneg_right (primeStep p d U hp) (pow_nonneg (vpos k U).le k)
        apply step.trans
        rw [add_mul,div_mul_eq_mul_div]
        apply (add_le_add (hb U) shrink).trans
        rw [Nat.cast_mul,Real.sqrt_mul hp0.le]
        have g := mul_le_mul_of_nonneg_left (gain p d hp divides) (mul_nonneg hK (Real.sqrt_nonneg (d:ℝ)))
        linarith only [g]

theorem solution (k : ℕ) (h : reduced k) : harmonic k := by
  obtain ⟨D,hD,baseCase⟩ := base k h
  let K := D*(width k+1)^k
  have wp : 0≤width k := by unfold width;positivity
  have hk : 0≤K := mul_nonneg hD (pow_nonneg (by linarith) _)
  have start (U : ℕ) : |harm 1 U| * V k U ^ k ≤ K := by
    have ratio : V k U ≤ (width k+1)*radius U := by
      unfold V
      nlinarith only [mul_nonneg wp (sub_nonneg.mpr (radiusOne U))]
    have hh := pow_le_pow_left₀ (vpos ..).le ratio k
    rw [mul_pow] at hh
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (by
      dsimp [K];nlinarith only [mul_le_mul_of_nonneg_right (baseCase U) (pow_nonneg (by linarith : 0≤width k+1) k)])
  refine ⟨16*K,by positivity,?_⟩
  intro q _ U
  have eq : GRH.reducedMoebiusHarmonic q U=harm q U := by
    unfold GRH.reducedMoebiusHarmonic harm
    rw [show Icc 1 U = Ioc 0 U by ext n; simp; omega]
    simp only [ZMod.isUnit_iff_coprime]
  rw [eq]
  have hv : radius U ≤ V k U := by unfold V;linarith only [wp]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rpos U).le hv k) (abs_nonneg _)).trans
  exact (allQ k K hk start q (NeZero.pos q) U).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left (weightBounds q).2 (mul_nonneg hk (Real.sqrt_nonneg (q:ℝ)))])

-- Prove2me | solution 1 for GRH.uniform_abel_bound_for_finite_binomial_moments
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T15:45:29.573139+00:00
-- url     : https://prove2.me/submissions/61d93e44-c229-411a-80a2-7d26a384a414

import Definitions.hex_7a.hex_57.Def_GRH_BinomialMoebius
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset GRH.BinomialMoebius

private theorem rowBound (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) (n k : ℕ) :
    0 ≤ weight x r n k ∧ weight x r n k ≤ (x+r)^n := by
  have pos (m : ℕ) : 0 ≤ weight x r n m := by unfold weight;positivity
  refine ⟨pos k,?_⟩
  by_cases h : k < n+1
  · have b : weight x r n k ≤ ∑ m ∈ range (n+1), weight x r n m :=
      single_le_sum (fun m _ => pos m) (mem_range.mpr h)
    rw [add_comm x r,add_pow]
    exact b
  · have hh : n<k := by omega
    simp only [weight,Nat.choose_eq_zero_of_lt hh,Nat.cast_zero,mul_zero]
    exact pow_nonneg (add_nonneg hx hr) _

private theorem next (x r : ℝ) (n k : ℕ) :
    weight x r (n+1) k = x*weight x r n k + r*(if k=0 then 0 else weight x r n (k-1)) := by
  cases k with
  | zero => simp [weight,pow_succ,mul_comm]
  | succ k =>
    simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
    rcases lt_trichotomy k n with h|e|h
    · have h1 : n+1-(k+1)=n-k := by omega
      have h2 : x^(n-k)=x^(n-(k+1))*x := by rw [show n-k=n-(k+1)+1 by omega,pow_succ]
      simp only [weight,Nat.choose_succ_succ',Nat.cast_add,h1,h2,pow_succ r]
      ring
    · subst k
      simp [weight,pow_succ,mul_comm]
    · have e1 : n+1<k+1 := by omega
      have e2 : n<k+1 := by omega
      simp [weight,Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt e1,Nat.choose_eq_zero_of_lt e2]

private theorem difference (x r : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hr : 0 ≤ r) (n k : ℕ) :
    |weight x r n k-weight x r (n+1) k| ≤ (1-x+r)*(x+r)^n := by
  let w := weight x r n k
  let v := if k=0 then 0 else weight x r n (k-1)
  have hw := rowBound x r hx hr n k
  have hv : 0 ≤ v ∧ v ≤ (x+r)^n := by
    dsimp only [v]
    split
    · exact ⟨le_rfl,pow_nonneg (add_nonneg hx hr) _⟩
    · exact rowBound x r hx hr n _
  rw [next]
  change |w-(x*w+r*v)| ≤ _
  rw [show w-(x*w+r*v)=(1-x)*w-r*v by ring]
  have h := abs_sub ((1-x)*w) (r*v)
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hx1) hw.1),abs_of_nonneg (mul_nonneg hr hv.1)] at h
  have hw' : w ≤ (x+r)^n := hw.2
  nlinarith only [h,mul_le_mul_of_nonneg_left hw' (sub_nonneg.mpr hx1),mul_le_mul_of_nonneg_left hv.2 hr]

private theorem geometricMoments (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    let G := 1/(1-z)
    (∑ n ∈ range N, z^n) ≤ G ∧ (N:ℝ)*z^N ≤ G ∧
      (∑ n ∈ range N, ((n:ℝ)+1)*z^n) ≤ G^2 := by
  let G := 1/(1-z)
  have hp : 0 < 1-z := by linarith
  have hG : G*(1-z)=1 := by dsimp only [G];field_simp
  have h0 : (∑ n ∈ range N, z^n) ≤ G := by
    apply (le_div_iff₀ hp).mpr
    rw [geom_sum_mul_neg]
    linarith only [pow_nonneg hz N]
  have h1 : (N:ℝ)*z^N ≤ G := by
    refine le_trans ?_ h0
    calc
      _ = ∑ _n ∈ range N, z^N := by simp
      _ ≤ _ := sum_le_sum (fun n hn => pow_le_pow_of_le_one hz hz1.le (mem_range.mp hn).le)
  have ident (m : ℕ) : (∑ n ∈ range m, ((n:ℝ)+1)*z^n)*(1-z) =
      (∑ n ∈ range m, z^n)-(m:ℝ)*z^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [sum_range_succ,Nat.cast_succ,pow_succ]
      rw [add_mul,ih]
      ring
  refine ⟨h0,h1,?_⟩
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [ident,show G^2*(1-z)=G by rw [pow_two,mul_assoc,hG,mul_one]]
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hz _))).trans h0

theorem solution (a : ℕ → ℂ) (j k N : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (partialBound : ∀ m ≤ N, ‖∑ n ∈ range m, a n‖ ≤ A+B*m) :
    ‖momentAt a N (center j) (radius j) k‖ ≤ 8*A+32*(scale j:ℝ)*B := by
  let D : ℝ := scale j
  let x := center j
  let r := radius j
  let z := x+r
  let w := fun n => weight x r n k
  let S := fun m : ℕ => ∑ n ∈ range m, a n
  have hD1 : 1 ≤ D := by change (1:ℝ) ≤ ((2^j:ℕ):ℝ);exact_mod_cast Nat.one_le_two_pow
  have hD : 0 < D := by linarith
  have hx : 0 ≤ x := by change 0 ≤ 1-1/D;have h := (div_le_one hD).mpr hD1;linarith
  have hx1 : x ≤ 1 := by change 1-1/D ≤ 1;linarith only [show 0 ≤ 1/D by positivity]
  have hr : 0 ≤ r := by change 0 ≤ 3/(4*D);positivity
  have z0 : 0 ≤ z := add_nonneg hx hr
  have hz : 1-z=1/(4*D) := by dsimp only [z,x,r,center,radius,D];ring
  have z1 : z<1 := by linarith only [hz,show 0<1/(4*D) by positivity]
  have hvar : 1-x+r=7/(4*D) := by dsimp only [x,r,center,radius,D];ring
  have geometric := geometricMoments z z0 z1 N
  dsimp only at geometric
  rw [hz,one_div_one_div] at geometric
  have ident (m : ℕ) : (∑ n ∈ range m, a n*(w n:ℂ)) =
      S m*(w m:ℂ)+∑ n ∈ range m, S (n+1)*((w n-w (n+1):ℝ):ℂ) := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      rw [sum_range_succ,ih,sum_range_succ]
      have hsm : S (m+1)=S m+a m := sum_range_succ ..
      rw [hsm,Complex.ofReal_sub]
      ring
  have edge : ‖S N*(w N:ℂ)‖ ≤ A+4*D*B := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rowBound x r hx hr N k).1]
    have b := mul_le_mul (partialBound N le_rfl) (rowBound x r hx hr N k).2
      (rowBound x r hx hr N k).1 (show 0≤A+B*N by positivity)
    have hzN : z^N ≤ 1 := pow_le_one₀ z0 z1.le
    change ‖S N‖*w N ≤ (A+B*N)*z^N at b
    nlinarith only [b,mul_le_mul_of_nonneg_left hzN hA,mul_le_mul_of_nonneg_right geometric.2.1 hB]
  have variation : ‖∑ n ∈ range N, S (n+1)*((w n-w (n+1):ℝ):ℂ)‖ ≤ 7*A+28*D*B := by
    calc
      _ ≤ ∑ n ∈ range N, (7/(4*D))*(A*z^n+B*(((n:ℝ)+1)*z^n)) :=
        (norm_sum_le ..).trans (sum_le_sum (fun n hn => by
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
          have d := difference x r hx hx1 hr n k
          rw [hvar] at d
          have b := mul_le_mul (partialBound (n+1) (mem_range.mp hn)) d (abs_nonneg _) (show 0≤A+B*((n+1:ℕ):ℝ) by positivity)
          push_cast at b
          change ‖S (n+1)‖*|w n-w (n+1)| ≤ (A+B*((n:ℝ)+1))*(7/(4*D)*z^n) at b
          exact b.trans_eq (by ring)))
      _ = (7/(4*D))*(A*(∑ n ∈ range N, z^n)+B*(∑ n ∈ range N, ((n:ℝ)+1)*z^n)) := by
        rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum]
      _ ≤ (7/(4*D))*(A*(4*D)+B*(4*D)^2) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left geometric.1 hA) (mul_le_mul_of_nonneg_left geometric.2.2 hB)) (by positivity)
      _ = _ := by field_simp;ring
  change ‖∑ n ∈ range N, a n*(w n:ℂ)‖ ≤ _
  rw [ident]
  exact (norm_add_le _ _).trans (by linarith only [edge,variation])

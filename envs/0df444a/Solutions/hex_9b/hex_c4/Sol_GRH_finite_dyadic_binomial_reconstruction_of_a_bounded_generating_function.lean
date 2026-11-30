-- Prove2me | solution 1 for GRH.finite_dyadic_binomial_reconstruction_of_a_bounded_generating_function
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T15:45:28.747895+00:00
-- url     : https://prove2.me/submissions/e864af9b-961e-4273-9e06-60ffaa0c31c2

import Definitions.hex_7a.hex_57.Def_GRH_BinomialMoebius
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset GRH.BinomialMoebius

private theorem expanded (x r t : ℝ) (n L : ℕ) (hn : n < L) :
    (∑ k ∈ range L, weight x r n k*t^k) = (x+r*t)^n := by
  calc
    _ = ∑ k ∈ range (n+1), weight x r n k*t^k := by
      symm
      apply sum_subset (range_mono hn)
      intro k _ hk
      have h : n<k := by simpa using hk
      simp [weight,Nat.choose_eq_zero_of_lt h]
    _ = (r*t+x)^n := by
      rw [add_pow]
      apply sum_congr rfl
      intro k _
      rw [mul_pow]
      dsimp only [weight]
      ring
    _ = _ := by rw [add_comm x]

private theorem remainder (x r t u : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (htu : t ≤ u) (hu : u ≤ 1) (n K : ℕ) :
    let e := (x+r*t)^n-∑ k ∈ range K, weight x r n k*t^k
    0 ≤ e ∧ e ≤ u^K*(x+r)^n := by
  have pos (k : ℕ) : 0 ≤ weight x r n k := by unfold weight;positivity
  have exp := expanded x r t n (K+(n+1)) (by omega)
  rw [sum_range_add] at exp
  have total := expanded x r 1 n (K+(n+1)) (by omega)
  simp only [one_pow,mul_one] at total
  rw [sum_range_add] at total
  dsimp only
  rw [←exp,add_sub_cancel_left]
  refine ⟨sum_nonneg (fun k _ => mul_nonneg (pos _) (pow_nonneg ht _)),?_⟩
  calc
    _ ≤ ∑ k ∈ range (n+1), weight x r n (K+k)*u^K := by
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ht htu _).trans
        (pow_le_pow_of_le_one (ht.trans htu) hu (by omega))) (pos _)
    _ = u^K*∑ k ∈ range (n+1), weight x r n (K+k) := by rw [←sum_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [total,sum_nonneg (s:=range K) (fun k _ => pos k)])
      (pow_nonneg (ht.trans htu) _)

private theorem geometric (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    (∑ n ∈ range N, z^n) ≤ 1/(1-z) := by
  apply (le_div_iff₀ (by linarith)).mpr
  rw [geom_sum_mul_neg]
  linarith only [pow_nonneg hz N]

private theorem cutoffDecay (B : ℕ) (hB : 0 < B) (y : ℝ) (hy : 0 ≤ y) (he : (1-y)*(B:ℝ)=1) :
    y^B ≤ 1/2 := by
  have bp : (0:ℝ)<B := by exact_mod_cast hB
  have hp : 0<1-y := by by_contra! nh;have h := mul_nonpos_of_nonpos_of_nonneg nh bp.le;linarith
  have lower : (B:ℝ)*y^B ≤ ∑ n ∈ range B, y^n := by
    calc
      _ = ∑ _n ∈ range B, y^B := by simp
      _ ≤ _ := sum_le_sum (fun n hn => pow_le_pow_of_le_one hy (by linarith) (mem_range.mp hn).le)
  have h := mul_le_mul_of_nonneg_right lower hp.le
  rw [geom_sum_mul_neg] at h
  rw [show (B:ℝ)*y^B*(1-y)=((1-y)*B)*y^B by ring,he,one_mul] at h
  linarith

private theorem finitePart (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (x r t u : ℝ)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1)
    (N K : ℕ) :
    ‖(∑ n ∈ range N, a n*((x+r*t)^n:ℝ)) -
      ∑ k ∈ range K, momentAt a N x r k*(t^k:ℝ)‖ ≤ u^K*∑ n ∈ range N, (x+r)^n := by
  let err := fun n : ℕ => (x+r*t)^n-∑ k ∈ range K, weight x r n k*t^k
  have eq : (∑ n ∈ range N, a n*((x+r*t)^n:ℝ)) - ∑ k ∈ range K, momentAt a N x r k*(t^k:ℝ) =
      ∑ n ∈ range N, a n*(err n:ℝ) := by
    unfold momentAt
    simp_rw [sum_mul]
    rw [sum_comm,←sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    dsimp only [err]
    push_cast
    rw [mul_sub,mul_sum]
    congr 1
    exact sum_congr rfl (fun k _ => mul_assoc _ _ _)
  rw [eq,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun n _ => ?_)
  have h := remainder x r t u hx hr ht htu hu n K
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
  exact (mul_le_of_le_one_left h.1 (ha n)).trans h.2

private theorem degreeBound (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (j k N : ℕ) :
    ‖momentAt a N (center j) (radius j) k‖ ≤ (scale j:ℝ)*(3/4:ℝ)^k := by
  let D : ℝ := scale j
  let x := center j
  let r := radius j
  have hd1 : 1 ≤ D := by change (1:ℝ)≤((2^j:ℕ):ℝ);exact_mod_cast Nat.one_le_two_pow
  have hd : 0<D := zero_lt_one.trans_le hd1
  have hx : 0 ≤ x := by change 0 ≤ 1-1/D;linarith only [(div_le_one hd).mpr hd1]
  have hx1 : x < 1 := by change 1-1/D < 1;linarith only [one_div_pos.mpr hd]
  have hr : 0≤r := by change 0≤3/(4*D);positivity
  have pos (n : ℕ) : 0 ≤ weight x r n k := by unfold weight;positivity
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_eq_abs,abs_of_nonneg hx] : ‖x‖<1)
  have partBound := sum_le_hasSum (range N) (fun n _ => by positivity) hs
  have mass : (∑ n ∈ range N, weight x r n k) ≤ D*(3/4:ℝ)^k := by
    calc
      _ ≤ ∑ n ∈ range (k+N), weight x r n k := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun n _ _ => pos n)
      _ = r^k * ∑ n ∈ range N, ((n+k).choose k:ℝ)*x^n := by
        rw [sum_range_add,show (∑ n ∈ range k, weight x r n k)=0 by
          exact sum_eq_zero (fun n hn => by simp [weight,Nat.choose_eq_zero_of_lt (mem_range.mp hn)]),zero_add,mul_sum]
        apply sum_congr rfl
        intro n _
        simp only [weight,Nat.add_comm k n,Nat.add_sub_cancel]
        ring
      _ ≤ r^k * (1/(1-x)^(k+1)) := mul_le_mul_of_nonneg_left partBound (pow_nonneg hr _)
      _ = _ := by
        change (3/(4*D))^k * (1/(1-(1-1/D))^(k+1)) = D*(3/4:ℝ)^k
        rw [sub_sub_cancel,one_div_pow,one_div_one_div,pow_succ,show 3/(4*D)= (3/4)/D by ring,div_pow]
        field_simp
  change ‖∑ n ∈ range N, a n*(weight x r n k:ℂ)‖ ≤ _
  exact (norm_sum_le ..).trans ((sum_le_sum (fun n _ => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos n)]
    exact mul_le_of_le_one_left (pos n) (ha n))).trans mass)

theorem solution (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (j : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (hu : t ≤ 2/3) :
    let z := center j+radius j*t
    let F := ∑' n : ℕ, a n*(z^n:ℝ)
    ‖F-(∑ k ∈ range (orders j), moment a j k*(t^k:ℝ))‖ ≤ 3 ∧
    (∀ C : ℝ, 0 ≤ C → (∀ k<orders j, ‖moment a j k‖ ≤ C) → ‖F‖ ≤ 3*C+3) ∧
    ∀ M : ℕ, M ≤ orders j → ∀ C : ℝ, 0 ≤ C → (∀ k<M, ‖moment a j k‖ ≤ C) →
      ‖F‖ ≤ 3*C+2*(scale j:ℝ)*(1/2:ℝ)^M+3 := by
  let D : ℝ := scale j
  let x := center j
  let r := radius j
  let z := x+r*t
  let y := 1-1/(2*D)
  let N := length j
  let K := orders j
  have hD1 : 1 ≤ D := by change (1:ℝ) ≤ ((2^j:ℕ):ℝ);exact_mod_cast Nat.one_le_two_pow
  have hD : 0 < D := by linarith
  have hx : 0 ≤ x := by change 0 ≤ 1-1/D;have h := (div_le_one hD).mpr hD1;linarith
  have hr : 0 < r := by change 0 < 3/(4*D);positivity
  have z0 : 0 ≤ z := add_nonneg hx (mul_nonneg hr.le ht)
  have yval : x+r*(2/3)=y := by dsimp only [x,r,center,radius,y,D];ring
  have yz : z ≤ y := (add_le_add (le_refl x) (mul_le_mul_of_nonneg_left hu hr.le)).trans_eq yval
  have y1 : y < 1 := by dsimp [y];linarith only [show 0<1/(2*D) by positivity]
  have z1 := yz.trans_lt y1
  have gap : 1-(x+r)=1/(4*D) := by dsimp only [x,r,center,radius,D];ring
  have baseLt : x+r<1 := by linarith only [gap,show 0<1/(4*D) by positivity]
  have g := geometric (x+r) (add_nonneg hx hr.le) baseLt N
  rw [gap,one_div_one_div] at g
  have dk : (2/3:ℝ)^K ≤ (1/2:ℝ)^(j+1) := by
    change (2/3:ℝ)^(2*(j+1)) ≤ _
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hdj : D=(2:ℝ)^j := by dsimp only [D,scale];norm_cast
  have invD : (1/2:ℝ)^(j+1)=1/(2*D) := by rw [hdj,div_pow,pow_succ,one_pow];ring
  rw [invD] at dk
  have hfin := finitePart a ha x r t (2/3) hx hr.le ht hu (by norm_num) N K
  have trunc : ‖(∑ n ∈ range N, a n*(z^n:ℝ))-
      ∑ k ∈ range K, moment a j k*(t^k:ℝ)‖ ≤ 2 := by
    refine hfin.trans ((mul_le_mul dk g (sum_nonneg fun n _ => pow_nonneg (add_nonneg hx hr.le) _) (by positivity)).trans_eq ?_)
    field_simp
    norm_num
  have hB : 0 < 2*scale j := by dsimp [scale];positivity
  have hy := cutoffDecay (2*scale j) hB y (z0.trans yz) (by change (1-(1-1/(2*D)))*((2*scale j:ℕ):ℝ)=1;push_cast;change (1-(1-1/(2*D)))*(2*D)=1;field_simp;ring)
  have hzN : z^N ≤ 1/(2*D) := by
    calc
      _ ≤ y^N := pow_le_pow_left₀ z0 yz _
      _ = (y^(2*scale j))^(j+1) := by rw [←pow_mul];rfl
      _ ≤ (1/2:ℝ)^(j+1) := pow_le_pow_left₀ (pow_nonneg (z0.trans yz) _) hy _
      _ = _ := invD
  have htBound (n : ℕ) : ‖a n*(z^n:ℝ)‖ ≤ z^n := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg z0 _)]
    exact mul_le_of_le_one_left (pow_nonneg z0 _) (ha n)
  have hs := (summable_geometric_of_lt_one z0 z1).of_norm_bounded htBound
  have split := hs.sum_add_tsum_nat_add N
  have tail : ‖∑' n : ℕ, a (n+N)*(z^(n+N):ℝ)‖ ≤ 1 := by
    have hgeo := (hasSum_geometric_of_lt_one z0 z1).mul_right (z^N)
    have hh := tsum_of_norm_bounded hgeo (fun n : ℕ => (htBound (n+N)).trans_eq (pow_add z n N))
    refine hh.trans ?_
    rw [←div_eq_inv_mul]
    exact (div_le_one (by linarith only [z1])).mpr (hzN.trans (by dsimp only [y] at yz;linarith))
  let pol := ∑ k ∈ range K, moment a j k*(t^k:ℝ)
  let F := ∑' n : ℕ, a n*(z^n:ℝ)
  have error : ‖F-pol‖ ≤ 3 := by
    dsimp only [F]
    rw [←split,add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith only [trunc,tail])
  change ‖F-pol‖ ≤ 3 ∧ _
  have low (M : ℕ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ k<M, ‖moment a j k‖ ≤ C) :
      ‖∑ k ∈ range M, moment a j k*(t^k:ℝ)‖ ≤ 3*C := by
    have gt := geometric (2/3) (by norm_num) (by norm_num) M
    calc
      _ ≤ ∑ k ∈ range M, C*(2/3:ℝ)^k := (norm_sum_le ..).trans (sum_le_sum (fun k hk => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht _)]
        exact mul_le_mul (h k (mem_range.mp hk)) (pow_le_pow_left₀ ht hu _) (pow_nonneg ht _) hC))
      _ ≤ _ := by rw [←mul_sum];nlinarith only [mul_le_mul_of_nonneg_left gt hC]
  have tri := norm_add_le (F-pol) pol
  rw [sub_add_cancel] at tri
  refine ⟨error,fun C hC h => by linarith only [tri,error,low K C hC h],?_⟩
  intro M hM C hC h
  let f := fun k => moment a j k*(t^k:ℝ)
  have hi (k : ℕ) : ‖f k‖ ≤ D*(1/2:ℝ)^k := by
    dsimp only [f]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht _)]
    refine (mul_le_mul (degreeBound a ha j k N) (pow_le_pow_left₀ ht hu k) (pow_nonneg ht _) (by positivity)).trans_eq ?_
    change (D*(3/4:ℝ)^k)*(2/3:ℝ)^k = D*(1/2:ℝ)^k
    rw [mul_assoc,←mul_pow];norm_num
  have tailPol : ‖∑ n ∈ range (K-M), f (M+n)‖ ≤ 2*D*(1/2:ℝ)^M := by
    calc
      _ ≤ ∑ n ∈ range (K-M), D*(1/2:ℝ)^(M+n) := (norm_sum_le ..).trans (sum_le_sum (fun n _ => hi _))
      _ = (D*(1/2:ℝ)^M)*(∑ n ∈ range (K-M), (1/2:ℝ)^n) := by simp_rw [pow_add,←mul_assoc];rw [mul_sum]
      _ ≤ _ := by
        have g := geometric (1/2) (by norm_num) (by norm_num) (K-M)
        norm_num at g
        nlinarith only [mul_le_mul_of_nonneg_left g (show 0≤D*(1/2:ℝ)^M by positivity)]
  have both := norm_add_le (∑ k ∈ range M, f k) (∑ n ∈ range (K-M), f (M+n))
  rw [←sum_range_add,show M+(K-M)=K by change M≤K at hM;omega] at both
  change ‖pol‖ ≤ _ at both
  have lo : ‖∑ k ∈ range M, f k‖ ≤ 3*C := low M C hC h
  change ‖F‖ ≤ 3*C+2*D*(1/2:ℝ)^M+3
  linarith only [tri,error,both,lo,tailPol]

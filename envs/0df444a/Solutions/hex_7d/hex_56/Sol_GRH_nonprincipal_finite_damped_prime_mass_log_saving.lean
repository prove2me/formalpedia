-- Prove2me | solution 1 for GRH.nonprincipal_finite_damped_prime_mass_log_saving
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T03:14:52.411791+00:00
-- url     : https://prove2.me/submissions/7505a7fe-2003-4141-b7fc-3b88169ea5ef

import Theorems.hex_d5.hex_1e.Thm_GRH_nonprincipal_prime_prefix_three_log_saving
import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

private noncomputable abbrev partialMass (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), a i
private noncomputable abbrev L (n : ℕ) := 1+Real.log n
private noncomputable abbrev g (u : ℝ) (n : ℕ) := (n:ℝ)^(-u)/n
private noncomputable def logKernel (n : ℕ) : ℝ := 1 / ((n:ℝ)*(1+Real.log n)^2)

-- The dyadic condensation argument is reused from our prime-deficit proof.
private theorem logKernel_summable : Summable logKernel := by
  apply (summable_condensed_iff_of_nonneg (fun n => by unfold logKernel;positivity) ?_).mp
  · have hs : Summable (fun n : ℕ => (((n+1:ℕ):ℝ)^2)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
    let L := Real.log 2
    have hL : 0<L := Real.log_pos (by norm_num)
    have hL1 : L≤1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      dsimp [L];linarith
    refine Summable.of_nonneg_of_le (f:=fun n : ℕ => (L^2)⁻¹ * (((n+1:ℕ):ℝ)^2)⁻¹)
      (fun n => by unfold logKernel;positivity) ?_ (hs.mul_left _)
    intro n
    unfold logKernel
    simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_succ]
    change (2:ℝ)^n * (1 / (2^n*(1+n*L)^2)) ≤ _
    have e : (2:ℝ)^n * (1 / (2^n*(1+n*L)^2)) = ((1+n*L)^2)⁻¹ := by field_simp
    rw [e,← mul_inv,← mul_pow]
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [hL1]
  · intro m n hm hmn
    have hm1 : 1≤(m:ℝ) := by exact_mod_cast hm
    have hab : (m:ℝ)≤(n:ℝ) := by exact_mod_cast hmn
    have hp : 0<(m:ℝ) := by linarith
    have hlog := Real.log_nonneg hm1
    unfold logKernel
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul hab (pow_le_pow_left₀ (by linarith) (by linarith [Real.log_le_log hp hab]) 2)
      (sq_nonneg _) (hp.le.trans hab)

private lemma diff_g (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ g u n - g u (n+1) ∧ g u n - g u (n+1) ≤ 2/(n:ℝ)^2 := by
  have x0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have x1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let r : ℝ := (n:ℝ)/((n:ℝ)+1)
  have r0 : 0<r := by dsimp [r];positivity
  have r1 : r≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have invg (i : ℕ) (hi : 0 < (i:ℝ)) : g u i = ((i:ℝ)^(1+u))⁻¹ := by
    rw [g,Real.rpow_neg hi.le,Real.rpow_add hi,Real.rpow_one];ring
  have rel : g u (n+1) = g u n*r^(1+u) := by
    rw [invg _ (by positivity),invg _ x0]
    dsimp [r]; push_cast
    rw [Real.div_rpow x0.le (by positivity)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos x0 (1+u))]
  have lo : r^2 ≤ r^(1+u) := by
    rw [←Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge r0 r1 (by linarith)
  have hi : r^(1+u) ≤ 1 := Real.rpow_le_one r0.le r1 (by linarith)
  have g0 : 0≤g u n := by dsimp [g]; positivity
  have g1 : g u n ≤ 1/(n:ℝ) := div_le_div_of_nonneg_right
    (Real.rpow_le_one_of_one_le_of_nonpos x1 (by linarith)) x0.le
  have step : 1-r^2 ≤ 2/(n:ℝ) := by
    dsimp [r]; field_simp; nlinarith [sq_nonneg (n:ℝ)]
  rw [rel,←mul_one_sub]
  refine ⟨mul_nonneg g0 (sub_nonneg.mpr hi),?_⟩
  calc g u n*(1-r^(1+u)) ≤ (1/(n:ℝ))*(2/(n:ℝ)) :=
         mul_le_mul g1 (by linarith only [lo,step]) (sub_nonneg.mpr hi) (by positivity)
       _ = _ := by ring

private lemma abel_tail (a t : ℕ → ℝ) (k N : ℕ) (hkN : k ≤ N) :
    ∑ i ∈ Ico (k+1) (N+1), a i*t i =
      partialMass a N*t N - partialMass a k*t k + ∑ i ∈ Ico k N, partialMass a i*(t i-t (i+1)) := by
  induction N, hkN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top (Nat.succ_le_succ hn),sum_Ico_succ_top hn,ih]
    have h : partialMass a (n+1) = partialMass a n + a (n+1) := sum_range_succ _ _
    rw [h];ring

private lemma near (k : ℕ) (hk : 1 ≤ k) (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ Real.log n) :
    let u := ((k:ℝ)^2)⁻¹
    |(∑ i ∈ range (k+1), a i*(i:ℝ)^(-u)) - partialMass a k| ≤ 8 := by
  let u := ((k:ℝ)^2)⁻¹
  have hk1 : (1:ℝ)≤k := by exact_mod_cast hk
  have hk0 : (0:ℝ)<k := by linarith
  have hu : 0<u := by dsimp [u]; positivity
  change |(∑ i ∈ range (k+1), a i*(i:ℝ)^(-u)) - ∑ i ∈ range (k+1),a i| ≤ 8
  rw [←sum_sub_distrib]
  calc _ ≤ ∑ i ∈ range (k+1), |a i*(i:ℝ)^(-u)-a i| := abs_sum_le_sum_abs _ _
       _ ≤ ∑ _i ∈ range (k+1), 4*(k:ℝ)*u := by
         apply sum_le_sum; intro i hi
         by_cases hz : i=0
         · subst i
           have h0 : a 0=0 := abs_nonpos_iff.mp (by simpa using ha 0)
           simp [h0];positivity
         have xi : 0 < (i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
         have xi1 : 1 ≤ (i:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
         have hlog := Real.log_nonneg xi1
         have hpow := Real.rpow_le_one_of_one_le_of_nonpos xi1 (by linarith : -u≤0)
         have he : 1 - (i:ℝ)^(-u) ≤ u*Real.log i := by
           rw [Real.rpow_def_of_pos xi];linarith [Real.add_one_le_exp (Real.log i * -u)]
         have hs := Real.log_le_rpow_div xi.le (by norm_num : 0<(1/2:ℝ))
         rw [←Real.sqrt_eq_rpow] at hs
         have hsq := pow_le_pow_left₀ hlog (show Real.log i ≤ 2*Real.sqrt i by linarith) 2
         have hik : (i:ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
         have h4 : (Real.log i)^2 ≤ 4*(k:ℝ) := by nlinarith only [hsq,Real.sq_sqrt xi.le,hik]
         rw [show a i*(i:ℝ)^(-u)-a i = -(a i*(1-(i:ℝ)^(-u))) by ring,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr hpow)]
         calc _ ≤ Real.log i *(u*Real.log i) := mul_le_mul (ha i) he (sub_nonneg.mpr hpow) hlog
              _ = (Real.log i)^2*u := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right h4 hu.le
       _ ≤ 8 := by simp [nsmul_eq_mul,u];field_simp; nlinarith

set_option maxHeartbeats 1500000 in
theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k N : ℕ, 2 ≤ k → k ≤ N →
      let u := ((k:ℝ)^2)⁻¹
      |∑ n ∈ range (N+1), (if n.Prime then Real.log n else 0)*(χ (n:ZMod q)).re *
        (n:ℝ)^(-u)/n*(min n k : ℕ)| * (1+Real.log k) ≤ C*(k:ℝ) := by
  obtain ⟨D,hD,hpre⟩ := GRH.nonprincipal_prime_prefix_three_log_saving q χ hχ
  let a (n : ℕ) := (if n.Prime then Real.log n else 0)*(χ (n:ZMod q)).re
  let T := ∑' n : ℕ, logKernel n
  have hT : 0≤T := tsum_nonneg fun n => by unfold logKernel; positivity
  have hkernel (n : ℕ) : 0≤logKernel n := by unfold logKernel;positivity
  have lpos (n : ℕ) (hn : 1≤n) : 1 ≤ L n := by
    change 1 ≤ 1+Real.log n
    linarith [Real.log_nonneg (by exact_mod_cast hn : 1≤(n:ℝ))]
  have ha (n : ℕ) : |a n| ≤ Real.log n := by
    by_cases hn : n.Prime
    · have hlog := Real.log_nonneg (by exact_mod_cast hn.one_le : (1:ℝ)≤n)
      simp only [a,hn,if_true,abs_mul,abs_of_nonneg hlog]
      exact mul_le_of_le_one_right hlog ((Complex.abs_re_le_norm _).trans (χ.norm_le_one _))
    · rcases n with _|n
      · simp [a]
      · simp only [a,hn,if_false,zero_mul,abs_zero]
        exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
  refine ⟨16+3*D+2*D*T,by positivity,?_⟩
  intro k N hk hN
  let u := ((k:ℝ)^2)⁻¹
  let w (n : ℕ) := a n*(n:ℝ)^(-u)/n*(min n k : ℕ)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
  have hk0 : (0:ℝ)<k := by linarith
  have hu : 0<u := by dsimp [u];positivity
  have hu1 : u≤1 := by dsimp [u];apply inv_le_one_of_one_le₀; nlinarith
  have Lk := lpos k (by omega)
  have Lk0 : 0<L k := by linarith
  have pref (n : ℕ) (hn : k ≤ n) : |partialMass a n| ≤ D*n/(L n)^3 := by
    have hn1 : 1≤n := by omega
    exact (le_div_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one (lpos n hn1)) 3)).mpr (hpre n hn1)
  have mono (n : ℕ) (hn : k ≤ n) : L k ≤ L n := by
    dsimp [L]; exact add_le_add_right (Real.log_le_log hk0 (by exact_mod_cast hn)) _
  have endpoint (n : ℕ) (hn : k≤n) : |partialMass a n*g u n| * L k ≤ D := by
    have hn1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
    have hn0 : 0<(n:ℝ) := by linarith
    have l1 := lpos n (by omega)
    have ln0 : 0<L n := by linarith
    have hg : g u n ≤ 1/(n:ℝ) := div_le_div_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)) hn0.le
    have hz : 0≤g u n := by dsimp [g];positivity
    rw [abs_mul,abs_of_nonneg hz]
    calc _ ≤ (D*n/(L n)^3)*(1/(n:ℝ))*(L n) := mul_le_mul
           (mul_le_mul (pref n hn) hg hz (by positivity)) (mono n hn) Lk0.le (by positivity)
         _ = D/(L n)^2 := by field_simp <;> ring
         _ ≤ D := div_le_self hD (one_le_pow₀ l1)
  have item (n : ℕ) (hn : k≤n) :
      |partialMass a n*(g u n-g u (n+1))| * L k ≤ (2*D)*logKernel n := by
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have ln0 : 0<L n := by linarith [lpos n (by omega)]
    have step := diff_g u hu hu1 n (by omega)
    rw [abs_mul,abs_of_nonneg step.1]
    calc _ ≤ (D*n/(L n)^3)*(2/(n:ℝ)^2)*(L n) := mul_le_mul
           (mul_le_mul (pref n hn) step.2 step.1 (by positivity)) (mono n hn) Lk0.le (by positivity)
         _ = _ := by change _ = 2*D*(1/((n:ℝ)*(L n)^2));field_simp <;> ring
  have hpart : (∑ n ∈ Ico k N, |partialMass a n*(g u n-g u (n+1))|)*L k ≤ 2*D*T := by
    rw [sum_mul]
    calc _ ≤ ∑ n ∈ Ico k N,(2*D)*logKernel n := sum_le_sum fun n hn => item n (mem_Ico.mp hn).1
         _ = (2*D)*∑ n ∈ Ico k N,logKernel n := (mul_sum ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (logKernel_summable.sum_le_tsum _ (fun n _ => hkernel n)) (by positivity)
  let tail := ∑ i ∈ Ico (k+1) (N+1), a i*g u i
  have htail : |tail| * L k ≤ 2*D+2*D*T := by
    dsimp only [tail]
    rw [abel_tail a (g u) k N hN]
    have h := abs_add_le (partialMass a N*g u N-partialMass a k*g u k)
          (∑ i ∈ Ico k N, partialMass a i*(g u i-g u (i+1)))
    have h' := abs_sub (partialMass a N*g u N) (partialMass a k*g u k)
    have h'' := abs_sum_le_sum_abs (fun i => partialMass a i*(g u i-g u (i+1))) (Ico k N)
    calc _ ≤ (|partialMass a N*g u N| + |partialMass a k*g u k| +
             ∑ i ∈ Ico k N, |partialMass a i*(g u i-g u (i+1))|)*L k :=
               mul_le_mul_of_nonneg_right (by linarith only [h,h',h'']) Lk0.le
         _ ≤ _ := by linarith only [endpoint N hN,endpoint k le_rfl,hpart]
  let small := ∑ i ∈ range (k+1), a i*(i:ℝ)^(-u)
  have hs : |small| ≤ 8+|partialMass a k| := by
    have h := near k (by omega) a ha
    calc |small| = |(small-partialMass a k)+partialMass a k| := by rw [sub_add_cancel]
         _ ≤ _ := (abs_add_le ..).trans (by simpa [small,u] using add_le_add_left h |partialMass a k|)
  have hnear : |small| * L k ≤ 16*k+D*k := by
    have hlog : L k ≤ 2*(k:ℝ) := by
      dsimp [L];linarith [Real.log_le_sub_one_of_pos hk0]
    have hp : |partialMass a k| * L k ≤ D*k := by
      calc _ ≤ |partialMass a k| * (L k)^3 := mul_le_mul_of_nonneg_left (le_self_pow₀ Lk (by decide)) (abs_nonneg _)
           _ ≤ _ := hpre k (by omega)
    linarith only [mul_le_mul_of_nonneg_right hs Lk0.le,hlog,hp]
  have total : ∑ n ∈ range (N+1),w n = small + (k:ℝ)*tail := by
    rw [←sum_range_add_sum_Ico _ (Nat.succ_le_succ hN)]
    dsimp only [small,tail];rw [mul_sum]
    congr 1
    · apply sum_congr rfl;intro n hn
      have hnk := Nat.lt_succ_iff.mp (mem_range.mp hn)
      by_cases hn0 : n=0
      · subst n; simp [w,a]
      · dsimp only [w];rw [min_eq_left hnk];exact div_mul_cancel₀ _ (by exact_mod_cast hn0)
    · apply sum_congr rfl;intro n hn
      have hnk : k≤n := by have := (mem_Ico.mp hn).1;omega
      simp only [w,g,min_eq_right hnk];ring
  change |∑ n ∈ range (N+1),w n| * L k ≤ (16+3*D+2*D*T)*(k:ℝ)
  rw [total]
  have bound := mul_le_mul_of_nonneg_right (abs_add_le small ((k:ℝ)*tail)) Lk0.le
  rw [abs_mul,abs_of_nonneg hk0.le] at bound
  linarith only [bound,hnear,mul_le_mul_of_nonneg_left htail hk0.le]

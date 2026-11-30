-- Prove2me | solution 1 for GRH.damped_prime_mass_has_uniform_finite_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:57:36.877488+00:00
-- url     : https://prove2.me/submissions/8cc463ca-4e11-49fb-bbea-12fd7f609886

import Mathlib
open Finset Filter ArithmeticFunction MeasureTheory Set
open scoped Topology

private lemma power_tail (N : ℕ) (hN : 0 < N) (v : ℝ) (hv : 0 < v) :
    ∑' n : ℕ, (((n+(N+1):ℕ):ℝ)^(-1-v)) ≤ (N:ℝ)^(-v)/v := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have ha : AntitoneOn (fun x : ℝ => x^(-1-v)) (Ici (N:ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hn.trans_le hx) hxy (by linarith)
  have he : -1-v < -1 := by linarith
  have h := ha.tsum_comp_add_le_integral N (integrableOn_Ioi_rpow_of_lt he hn)
    (fun t ht => Real.rpow_nonneg (hn.trans ht).le _)
  rw [integral_Ioi_rpow_of_lt he hn, show -1-v+1 = -v by ring] at h
  simpa only [Nat.add_assoc, neg_div_neg_eq] using h

set_option maxHeartbeats 900000 in
theorem solution (k : ℕ) (hk : 2 ≤ k) (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) :
    let u := ((k:ℝ)^2)⁻¹
    let N := k^(12*k^2)
    let w := fun n : ℕ => (if n.Prime then Real.log n else 0) * b n *
      (n:ℝ)^(-u) / n * (min n k : ℕ)
    Summable w ∧ (∑' i : ℕ, |w (i+(N+1))|) ≤ 4/(k:ℝ) ∧
      |(∑' n : ℕ, w n) - ∑ n ∈ range (N+1), w n| ≤ 4/(k:ℝ) := by
  let u := ((k:ℝ)^2)⁻¹
  let v := u/2
  let N := k^(12*k^2)
  let w (n : ℕ) := (if n.Prime then Real.log n else 0) * b n *
      (n:ℝ)^(-u) / n * (min n k : ℕ)
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hN : 0<N := pow_pos (by omega : 0<k) _
  have hu : 0<u := by dsimp [u]; positivity
  have hv : 0<v := by dsimp [v]; positivity
  have maj (n : ℕ) : |w n| ≤ ((k:ℝ)/v)*(n:ℝ)^(-1-v) := by
    by_cases hz : n=0
    · subst n; simp [w]; positivity
    have hn : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have h1 : 1≤(n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hl := Real.log_nonneg h1
    have hlog : |(if n.Prime then Real.log (n:ℝ) else 0)*b n| ≤ (n:ℝ)^v/v := by
      by_cases hp : n.Prime
      · rw [if_pos hp,abs_mul,abs_of_nonneg hl]
        exact (mul_le_of_le_one_right hl (hb n)).trans (Real.log_le_rpow_div hn.le hv)
      · simp [hp]; positivity
    have hr : (n:ℝ)^v*(n:ℝ)^(-u)/n = (n:ℝ)^(-1-v) := by
      rw [←Real.rpow_add hn, ←Real.rpow_sub_one hn.ne']
      congr 1; dsimp [v];ring
    have hmin : ((min n k : ℕ):ℝ) ≤ k := by exact_mod_cast min_le_right n k
    change |((if n.Prime then Real.log n else 0)*b n)*(n:ℝ)^(-u)/n*(min n k : ℕ)| ≤ _
    rw [abs_mul,abs_div,abs_mul,abs_of_nonneg (Real.rpow_nonneg hn.le _),
        abs_of_nonneg hn.le,abs_of_nonneg (show 0 ≤ ((min n k : ℕ):ℝ) from Nat.cast_nonneg _)]
    calc _ ≤ ((n:ℝ)^v/v)*(n:ℝ)^(-u)/n*(k:ℝ) := by
           exact mul_le_mul (div_le_div_of_nonneg_right
             (mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hn.le _)) hn.le) hmin
             (Nat.cast_nonneg _) (by positivity)
         _ = ((k:ℝ)/v)*(n:ℝ)^(-1-v) := by rw [←hr]; ring
  have hseries : Summable (fun n : ℕ => (n:ℝ)^(-1-v)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hs : Summable w := (hseries.mul_left ((k:ℝ)/v)).of_norm_bounded fun n => by
    simpa [Real.norm_eq_abs] using maj n
  have cut : (N:ℝ)^(-v) = ((k:ℝ)^6)⁻¹ := by
    dsimp [N]; rw [Nat.cast_pow, ←Real.rpow_natCast (x:=(k:ℝ)), ←Real.rpow_mul hk0.le]
    have h : ((12*k^2 : ℕ):ℝ)*(-v) = -6 := by
      push_cast; dsimp [v,u]; field_simp;ring
    rw [h, show (-6:ℝ) = -(6:ℝ) by norm_num,Real.rpow_neg hk0.le,Real.rpow_ofNat]
  have ht := power_tail N hN v hv
  have htail : (∑' i : ℕ, |w (i+(N+1))|) ≤ 4/(k:ℝ) := by
    have hs1 := (summable_nat_add_iff (N+1)).mpr hs.abs
    have hs2 := (summable_nat_add_iff (N+1)).mpr hseries
    calc
      _ ≤ ∑' i : ℕ, ((k:ℝ)/v)*((i+(N+1):ℕ):ℝ)^(-1-v) :=
        hs1.tsum_mono (hs2.mul_left _) fun i => maj _
      _ = ((k:ℝ)/v)*(∑' i : ℕ, ((i+(N+1):ℕ):ℝ)^(-1-v)) := tsum_mul_left
      _ ≤ ((k:ℝ)/v)*((N:ℝ)^(-v)/v) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 4/(k:ℝ) := by rw [cut];dsimp [v,u];field_simp;ring
  refine ⟨hs,htail,?_⟩
  change |(∑' n : ℕ, w n) - ∑ n ∈ range (N+1),w n| ≤ _
  rw [←hs.sum_add_tsum_nat_add (N+1),add_sub_cancel_left]
  have habs := norm_tsum_le_tsum_norm (f:=fun i : ℕ => w (i+(N+1))) ((summable_nat_add_iff (f:=fun i : ℕ => ‖w i‖) (N+1)).mpr hs.norm)
  exact (by simpa [Real.norm_eq_abs] using habs : |∑' i : ℕ, w (i+(N+1))| ≤ ∑' i : ℕ, |w (i+(N+1))|).trans htail

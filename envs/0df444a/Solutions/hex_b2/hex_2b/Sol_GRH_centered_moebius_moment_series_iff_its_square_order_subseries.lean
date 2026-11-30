-- Prove2me | solution 1 for GRH.centered_moebius_moment_series_iff_its_square_order_subseries
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T09:22:13.567839+00:00
-- url     : https://prove2.me/submissions/fdca2084-4517-4e0b-9930-ab3dffee5b26

import Theorems.hex_f4.hex_d6.Thm_GRH_all_logarithmic_orders_for_centered_bilinear_and_rational_sums
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology GRH.LogMoments

private noncomputable def term (x : ℝ) (k : ℕ) : ℝ := x^k/(k.factorial:ℝ)
private theorem termPos {x : ℝ} (h : 0≤x) (k : ℕ) : 0≤term x k :=
  div_nonneg (pow_nonneg h k) (Nat.cast_nonneg _)
private theorem step (x : ℝ) (k : ℕ) : term x (k+1)=term x k*(x/((k:ℝ)+1)) := by
  unfold term;rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,div_eq_mul_inv,mul_inv_rev];ring

private theorem up {x : ℝ} (xp : 0≤x) {i k : ℕ} (ik : i≤k) (small : x≤2*((i:ℝ)+1)) :
    term x k ≤ 2^(k-i)*term x i := by
  induction k,ik using Nat.le_induction with
  | base => simp
  | succ k ik ih =>
    have kj : (0:ℝ)<(k:ℝ)+1 := by positivity
    have h : (i:ℝ)≤k := by exact_mod_cast ik
    have e : x/((k:ℝ)+1)≤2 := (div_le_iff₀ kj).mpr (by linarith)
    rw [step,show k+1-i=k-i+1 by omega,pow_succ]
    exact (mul_le_mul_of_nonneg_left e (termPos xp k)).trans (by nlinarith only [ih])

private theorem down {x : ℝ} (xp : 0≤x) {k m : ℕ} (km : k≤ m) (large : (m:ℝ)≤x) :
    term x k ≤ term x m := by
  induction m,km using Nat.le_induction with
  | base => rfl
  | succ m km ih =>
    have prev : (m:ℝ)≤x := by push_cast at large;linarith
    have h : 1≤x/((m:ℝ)+1) := (one_le_div (by positivity)).mpr (by simpa only [Nat.cast_succ] using large)
    exact (ih prev).trans (by rw [step];exact le_mul_of_one_le_right (termPos xp m) h)

private theorem interpolate (x : ℝ) (xp : 0≤x) (k : ℕ) :
    term x k ≤ 2^(2*k.sqrt+1)*term x (k.sqrt^2)+term x ((k.sqrt+1)^2) := by
  let j := k.sqrt
  have ik : j^2≤k := Nat.sqrt_le' k
  have km : k<(j+1)^2 := Nat.lt_succ_sqrt' k
  have gap : k-j^2≤2*j+1 := by nlinarith only [Nat.sub_add_cancel ik,km]
  have sq : ((j+1)^2:ℕ)≤2*(j^2+1) := by nlinarith only [Nat.sub_add_cancel (show 1≤j+1 by omega),Nat.zero_le ((j-1)^2),sq_nonneg ((j:ℤ)-1)]
  by_cases small : x≤((j+1)^2:ℕ)
  · have realSq : (((j+1)^2:ℕ):ℝ)≤2*(((j^2:ℕ):ℝ)+1) := by exact_mod_cast sq
    have cap := up xp ik (small.trans realSq)
    exact cap.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) gap)
      (termPos xp (j^2))).trans (le_add_of_nonneg_right (termPos xp _)))
  · exact (down xp km.le (le_of_not_ge small)).trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (termPos xp _)))

private theorem absorb (r : ℝ) (rp : 0<r) (r1 : r<1) :
    ∃ s : ℝ, 0≤s ∧ s<1 ∧ ∃ F : ℝ, 0≤F ∧ ∀ k : ℕ, ((2:ℝ)^(2*k.sqrt+1)+1)*r^k ≤ F*s^k := by
  let s := (r+1)/2
  have rs : r<s := by dsimp [s];linarith
  have s1 : s<1 := by dsimp [s];linarith
  let v := s/r
  have vp : 1<v := (one_lt_div rp).mpr rs
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (4:ℝ) vp
  refine ⟨s,(rp.trans rs).le,s1,3*4^K,by positivity,?_⟩
  intro k
  let j := k.sqrt
  have j2 : j^2≤k := Nat.sqrt_le' k
  have fac : (4:ℝ)^j ≤ 4^K*v^k := by
    by_cases small : j≤K
    · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) small).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ vp.le))
    · have kj : K*j≤k := (Nat.mul_le_mul_right j (by omega : K≤j)).trans (by simpa only [pow_two] using j2)
      have a := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hK.le j
      rw [←pow_mul] at a
      exact (a.trans (pow_le_pow_right₀ vp.le kj)).trans
        (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans vp.le) _) (one_le_pow₀ (by norm_num : (1:ℝ)≤4)))
  have ident : (2:ℝ)^(2*j+1)=4^j*2 := by rw [pow_succ,pow_mul];norm_num
  have one : (1:ℝ)≤4^j := one_le_pow₀ (by norm_num)
  have cut : (2:ℝ)^(2*j+1)+1≤3*(4^K*v^k) := by rw [ident];linarith only [fac,one]
  have eq : v^k*r^k=s^k := by rw [←mul_pow];congr 1;exact div_mul_cancel₀ s rp.ne'
  change ((2:ℝ)^(2*j+1)+1)*r^k≤_
  nlinarith only [mul_le_mul_of_nonneg_right cut (pow_nonneg rp.le k),congrArg (fun z : ℝ => 3*4^K*z) eq]

private theorem pos {q : ℕ} [NeZero q] (a : ZMod q) (k n : ℕ) : 0≤coefficient q a k n := by
  unfold coefficient
  exact mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (pow_nonneg (Real.log_nonneg (by simp)) k)

private theorem complete {q : ℕ} [NeZero q] (a : ZMod q)
    (sparse : ∀ t : ℝ, 0<t → t<1/2 → Summable (fun j : ℕ => moment q a (j^2)*t^(j^2)/((j^2).factorial:ℝ))) :
    ∀ t : ℝ, 0<t → t<1/2 → Summable (fun k : ℕ => moment q a k*t^k/(k.factorial:ℝ)) := by
  intro t tp t1
  let η := (t+1/2)/2
  have mid : t<η := by dsimp [η];linarith
  have ep := tp.trans mid
  let V := fun j : ℕ => moment q a (j^2)*η^(j^2)/((j^2).factorial:ℝ)
  have vs : Summable V := sparse η ep (by dsimp [η];linarith)
  have bounded := GRH.all_logarithmic_orders_for_centered_bilinear_and_rational_sums.2.2 q a
  have m0 (k : ℕ) : 0≤ moment q a k := (pos a k 0).trans (le_ciSup (bounded k) 0)
  have v0 (j : ℕ) : 0≤V j := div_nonneg (mul_nonneg (m0 _) (pow_nonneg ep.le _)) (Nat.cast_nonneg _)
  let H := ∑' j, V j
  have hp : 0≤H := tsum_nonneg v0
  have hb (j : ℕ) : V j≤H := vs.le_tsum j (fun i _ => v0 i)
  have interm (k n : ℕ) : coefficient q a k n*η^k/k.factorial ≤ ((2:ℝ)^(2*k.sqrt+1)+1)*H := by
    let b := |GRH.centeredMoebiusBilinear q a n|/((n:ℝ)+1)
    let x := η * Real.log ((n:ℝ)+1)
    have bp : 0≤b := div_nonneg (abs_nonneg _) (by positivity)
    have xp : 0≤x := mul_nonneg ep.le (Real.log_nonneg (by simp))
    have eq (l : ℕ) : b*term x l=coefficient q a l n*η^l/l.factorial := by
      dsimp only [b,x,term,coefficient];rw [mul_pow];ring
    have sq (j : ℕ) : b*term x (j^2)≤H := by
      rw [eq]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_ciSup (bounded (j^2)) n)
        (pow_nonneg ep.le _)) (Nat.cast_nonneg _)).trans (hb j)
    rw [←eq]
    nlinarith only [mul_le_mul_of_nonneg_left (interpolate x xp k) bp,
      mul_le_mul_of_nonneg_left (sq k.sqrt) (show 0≤(2:ℝ)^(2*k.sqrt+1) by positivity),sq (k.sqrt+1)]
  have atη (k : ℕ) : moment q a k*η^k/k.factorial ≤ ((2:ℝ)^(2*k.sqrt+1)+1)*H := by
    have f : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
    apply (div_le_iff₀ f).mpr
    apply (le_div_iff₀ (pow_pos ep k)).mp
    apply ciSup_le
    intro n
    exact (le_div_iff₀ (pow_pos ep k)).mpr ((div_le_iff₀ f).mp (interm k n))
  let r := t/η
  obtain ⟨s,sp,s1,F,fp,absorb'⟩ := absorb r (div_pos tp ep) ((div_lt_one ep).mpr mid)
  have geo := (summable_geometric_of_lt_one sp s1).mul_left (H*F)
  apply Summable.of_nonneg_of_le _ _ geo
  · intro k;exact div_nonneg (mul_nonneg (m0 k) (pow_nonneg tp.le _)) (Nat.cast_nonneg _)
  · intro k
    have eq : moment q a k*t^k/k.factorial=(moment q a k*η^k/k.factorial)*r^k := by
      have er : t=η*r := (by rw [mul_comm,div_mul_cancel₀ t ep.ne'] : t=η*(t/η))
      calc
        _ = moment q a k*(η*r)^k/k.factorial := by rw [←er]
        _ = _ := by rw [mul_pow];ring
    rw [eq]
    have h := mul_le_mul_of_nonneg_right (atη k) (pow_nonneg (div_nonneg tp.le ep.le) k)
    nlinarith only [h,mul_le_mul_of_nonneg_left (absorb' k) hp]

theorem solution :
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ t : ℝ, 0<t → t<1/2 →
      Summable (fun k : ℕ => moment q a k*t^k/(k.factorial:ℝ))) ↔
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ t : ℝ, 0<t → t<1/2 →
      Summable (fun j : ℕ => moment q a (j^2)*t^(j^2)/((j^2).factorial:ℝ))) := by
  constructor
  · intro full q _ a ha t tp t1
    exact (full q a ha t tp t1).comp_injective (Nat.pow_left_injective (n:=2) (by decide))
  · intro h q _ a ha
    exact complete a (h q a ha)

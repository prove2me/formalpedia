-- Prove2me | solution 1 for GRH.centered_moebius_moments_at_factorial_order_five_thirds_with_logarithmic_weight
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T13:48:34.82994+00:00
-- url     : https://prove2.me/submissions/f30eb496-4abd-4100-9f0d-4f132de859db

import Theorems.hex_a6.hex_fc.Thm_GRH_centered_moebius_three_fifths_bound_with_iterated_logarithm_loss
import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open GRH.LogMoments

private noncomputable def vkShape (x : ℝ) := (x/(1+Real.log x))^(3/5:ℝ)

private theorem vkLogOne {x : ℝ} (hx : 1 ≤ x) : 1 ≤ 1+Real.log x := by
  linarith only [Real.log_nonneg hx]

private theorem vkBaseOne {x : ℝ} (hx : 1 ≤ x) : 1 ≤ x/(1+Real.log x) := by
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  apply (le_div_iff₀ (show 0 < 1+Real.log x by linarith only [vkLogOne hx])).2
  linarith only [Real.log_le_sub_one_of_pos hp]

private theorem vkShapeOne {x : ℝ} (hx : 1 ≤ x) : 1 ≤ vkShape x :=
  Real.one_le_rpow (vkBaseOne hx) (by norm_num)

private theorem vkShapeSquare {x : ℝ} (hx : 1 ≤ x) : x ≤ 49*(vkShape x)^2 := by
  let J := 1+Real.log x
  let U := x/J
  have hx0 : 0<x := lt_of_lt_of_le zero_lt_one hx
  have hJ : 0<J := by dsimp [J];linarith only [vkLogOne hx]
  have hU : 0≤U := div_nonneg hx0.le hJ.le
  have hat := Real.log_le_rpow_div hx0.le (by norm_num : (0:ℝ)<1/6)
  have ho := Real.one_le_rpow hx (by norm_num : (0:ℝ)≤1/6)
  have hlog : J ≤ 7*x^(1/6:ℝ) := by dsimp [J];linarith only [hat,ho]
  have he : x^(5/6:ℝ)*x^(1/6:ℝ)=x := by rw [←Real.rpow_add hx0,show (5/6:ℝ)+1/6=1 by norm_num,Real.rpow_one]
  have hpow : x^(5/6:ℝ) ≤ 7*U := by
    change _ ≤ 7*(x/J)
    rw [←mul_div_assoc,le_div_iff₀ hJ]
    calc _ ≤ x^(5/6:ℝ)*(7*x^(1/6:ℝ)) := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
      _ = 7*(x^(5/6:ℝ)*x^(1/6:ℝ)) := by ring
      _ = _ := by rw [he]
  have hv : U^(6/5:ℝ)=(vkShape x)^2 := by
    unfold vkShape
    rw [←Real.rpow_natCast,←Real.rpow_mul hU]
    norm_num [U,J]
  calc x = (x^(5/6:ℝ))^(6/5:ℝ) := by rw [←Real.rpow_mul hx0.le,show (5/6:ℝ)*(6/5)=1 by norm_num,Real.rpow_one]
    _ ≤ (7*U)^(6/5:ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hpow (by norm_num)
    _ = (7:ℝ)^(6/5:ℝ) * U^(6/5:ℝ) := Real.mul_rpow (by norm_num) hU
    _ ≤ _ := by
      rw [hv]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc (7:ℝ)^(6/5:ℝ) ≤ 7^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := by norm_num



private theorem weightBound {c : ℝ} (hc : 0<c) (hc1 : c ≤ 1) :
    ∃ A : ℝ, 0<A ∧ ∀ (L : ℝ), 1 ≤ L → ∀ k : ℕ,
      L^k ≤ ((⌈5*(k:ℝ)/3⌉₊).factorial:ℝ)*(A*(1+Real.log ((k:ℝ)+1)))^k*Real.exp (c*vkShape L) := by
  let b := c/2
  have hb : 0<b := by dsimp [b];positivity
  have hb1 : b ≤ 1 := by dsimp [b];linarith
  let D := 3+Real.log 49+2/b
  have hl49 : 0 ≤ Real.log 49 := Real.log_nonneg (by norm_num)
  have hD : 0<D := by dsimp [D];positivity
  let S := (1/b)^2
  have hS : 0<S := by dsimp [S];positivity
  refine ⟨S*D,mul_pos hS hD,?_⟩
  intro L hL k
  let z := (k:ℝ)+1
  let P := 1+Real.log z
  let J := 1+Real.log L
  let v := vkShape L
  let m := ⌈5*(k:ℝ)/3⌉₊
  have hz : 1 ≤ z := by dsimp [z];linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hzp : 0<z := lt_of_lt_of_le zero_lt_one hz
  have hP : 1 ≤ P := vkLogOne hz
  have hJ : 0<J := lt_of_lt_of_le zero_lt_one (vkLogOne hL)
  have hv : 0<v := lt_of_lt_of_le zero_lt_one (vkShapeOne hL)
  have hlog : J ≤ D*P + 2*(v/z) := by
    have h1 := Real.log_le_log (lt_of_lt_of_le zero_lt_one hL) (vkShapeSquare hL)
    change Real.log L ≤ Real.log (49*v^2) at h1
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hv.ne'),Real.log_pow,Nat.cast_ofNat] at h1
    have h2 := Real.log_le_sub_one_of_pos (div_pos hv hzp)
    rw [Real.log_div hv.ne' hzp.ne'] at h2
    have hbase : 1+Real.log 49+2*Real.log z ≤ (3+Real.log 49)*P := by
      dsimp [P];nlinarith only [Real.log_nonneg hz,mul_nonneg hl49 (Real.log_nonneg hz)]
    have hdom : 3+Real.log 49 ≤ D := by dsimp [D];linarith only [div_nonneg (by norm_num : (0:ℝ)≤2) hb.le]
    change 1+Real.log L ≤ _
    linarith only [h1,h2,hbase,mul_le_mul_of_nonneg_right hdom (le_trans zero_le_one hP)]
  let t := b*(v/z)
  have hDP : 2/b ≤ D*P :=
    (show 2/b ≤ D by dsimp [D];linarith only [hl49]).trans (le_mul_of_one_le_right hD.le hP)
  have hhold : 2*(v/z) ≤ (D*P)*t := by
    calc _ = (2/b)*t := by dsimp [t];field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hDP (by dsimp [t];positivity)
  have hJexp : J ≤ (D*P)*Real.exp t := by
    have h' : 1+t ≤ Real.exp t := by linarith only [Real.add_one_le_exp t]
    calc _ ≤ D*P+2*(v/z) := hlog
      _ ≤ (D*P)*(1+t) := by rw [mul_add,mul_one];linarith only [hhold]
      _ ≤ _ := mul_le_mul_of_nonneg_left h' (mul_nonneg hD.le (le_trans zero_le_one hP))
  have hkt : (k:ℝ)*t ≤ b*v := by
    have hkz : (k:ℝ) ≤ z := by dsimp [z];linarith
    calc _ = ((k:ℝ)/z)*(b*v) := by dsimp [t];ring
      _ ≤ 1*(b*v) := mul_le_mul_of_nonneg_right ((div_le_one hzp).2 hkz) (mul_nonneg hb.le hv.le)
      _ = _ := one_mul _
  have hJk : J^k ≤ (D*P)^k*Real.exp (b*v) := by
    calc _ ≤ ((D*P)*Real.exp t)^k := pow_le_pow_left₀ hJ.le hJexp k
      _ = (D*P)^k*Real.exp ((k:ℝ)*t) := by rw [mul_pow,Real.exp_nat_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hkt) (by positivity)
  have hmk : (k:ℝ) ≤ (3/5:ℝ)*(m:ℝ) := by
    have hh := Nat.le_ceil (5*(k:ℝ)/3)
    change _ ≤ (3/5:ℝ)*(⌈5*(k:ℝ)/3⌉₊:ℝ);linarith only [hh]
  have hmax : m ≤ 2*k := by
    apply Nat.ceil_le.mpr;push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hrat : (L/J)^k ≤ v^m := by
    calc _ = (L/J)^(k:ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (L/J)^((3/5:ℝ)*(m:ℝ)) := Real.rpow_le_rpow_of_exponent_le (vkBaseOne hL) hmk
      _ = _ := by rw [Real.rpow_mul (le_trans zero_le_one (vkBaseOne hL)),Real.rpow_natCast];rfl
  have hfac : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have he := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (b*v) (mul_nonneg hb.le hv.le) m)
  have hiv : 1 ≤ 1/b := (le_div_iff₀ hb).2 (by linarith)
  have hvm : v^m ≤ S^k*((m.factorial:ℝ)*Real.exp (b*v)) := by
    calc _ = (1/b)^m * (b*v)^m := by rw [←mul_pow];congr 1;field_simp
      _ ≤ (1/b)^(2*k)*(Real.exp (b*v)*(m.factorial:ℝ)) :=
        mul_le_mul (pow_le_pow_right₀ hiv hmax) he (pow_nonneg (mul_nonneg hb.le hv.le) m) (by positivity)
      _ = _ := by dsimp [S];rw [pow_mul];ring
  have hpair : Real.exp (b*v)*Real.exp (b*v)=Real.exp (c*v) := by
    rw [←Real.exp_add];congr 1;dsimp [b];ring
  calc L^k = (L/J)^k*J^k := by rw [←mul_pow,div_mul_cancel₀ _ hJ.ne']
    _ ≤ (S^k*((m.factorial:ℝ)*Real.exp (b*v)))*((D*P)^k*Real.exp (b*v)) :=
      mul_le_mul (hrat.trans hvm) hJk (pow_nonneg hJ.le _) (by positivity)
    _ = (m.factorial:ℝ)*((S*D)*P)^k*(Real.exp (b*v)*Real.exp (b*v)) := by
      rw [mul_pow,mul_pow,mul_pow];ring
    _ = _ := by rw [hpair]

theorem solution (q : ℕ) [NeZero q] :
    ∃ A : ℝ, 0<A ∧ ∃ K : ℝ, 0≤K ∧
      (∀ (a : ZMod q) (k : ℕ), 0 ≤ GRH.LogMoments.moment q a k ∧
        GRH.LogMoments.moment q a k ≤
          K*((⌈5*(k:ℝ)/3⌉₊).factorial:ℝ)*(A*(1+Real.log ((k:ℝ)+1)))^k) ∧
      ∀ (a : ZMod q) (t : ℝ), 0<t → t<1/A → Summable (fun k : ℕ =>
        GRH.LogMoments.moment q a k*t^k /
          (((⌈5*(k:ℝ)/3⌉₊).factorial:ℝ)*(1+Real.log ((k:ℝ)+1))^k)) := by
  classical
  obtain ⟨c,hc,K,hK,_,center,_,_⟩ := GRH.centered_moebius_three_fifths_bound_with_iterated_logarithm_loss q
  let d := min c 1
  have hd : 0<d := lt_min hc zero_lt_one
  obtain ⟨A,hA,weights⟩ := weightBound hd (min_le_right c 1)
  have pos (a : ZMod q) (k n : ℕ) : 0 ≤ coefficient q a k n :=
    mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (pow_nonneg (Real.log_nonneg (by simp)) k)
  have bound (a : ZMod q) (k n : ℕ) :
      coefficient q a k n ≤ K*((⌈5*(k:ℝ)/3⌉₊).factorial:ℝ)*(A*(1+Real.log ((k:ℝ)+1)))^k := by
    let L := 1+Real.log ((n:ℝ)+1)
    let v := vkShape L
    let b := |GRH.centeredMoebiusBilinear q a n|/((n:ℝ)+1)
    let Z := ((⌈5*(k:ℝ)/3⌉₊).factorial:ℝ)*(A*(1+Real.log ((k:ℝ)+1)))^k
    have hL : 1≤L := by dsimp [L];linarith only [Real.log_nonneg (by simp : (1:ℝ)≤(n:ℝ)+1)]
    have hv : 0≤v := le_trans zero_le_one (vkShapeOne hL)
    have bp : 0≤b := div_nonneg (abs_nonneg _) (by positivity)
    have Zp : 0≤Z := by dsimp [Z];exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hA.le (le_trans zero_le_one (vkLogOne (by simp)))) _)
    have hw : Real.exp (d*v) ≤ Real.exp (c*v) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left c 1) hv)
    have hn : b*Real.exp (d*v) ≤ K := by
      apply (mul_le_mul_of_nonneg_left hw bp).trans
      dsimp only [b];rw [div_mul_eq_mul_div];apply (div_le_iff₀ (by positivity)).mpr
      exact center a n
    change b*Real.log ((n:ℝ)+1)^k ≤ _
    have hpower : Real.log ((n:ℝ)+1)^k ≤ L^k :=
      pow_le_pow_left₀ (Real.log_nonneg (by simp)) (by dsimp [L];linarith) _
    calc _ ≤ b*(Z*Real.exp (d*v)) := mul_le_mul_of_nonneg_left (hpower.trans (weights L hL k)) bp
      _ = (b*Real.exp (d*v))*Z := by ring
      _ ≤ K*Z := mul_le_mul_of_nonneg_right hn Zp
      _ = _ := by dsimp [Z];ring
  have both (a : ZMod q) (k : ℕ) : 0 ≤ moment q a k ∧
      moment q a k ≤ K*((⌈5*(k:ℝ)/3⌉₊).factorial:ℝ)*(A*(1+Real.log ((k:ℝ)+1)))^k := by
    have hb : BddAbove (Set.range (coefficient q a k)) :=
      ⟨_,fun _ ⟨n,hn⟩ => hn ▸ bound a k n⟩
    exact ⟨(pos a k 0).trans (le_ciSup hb 0),ciSup_le (bound a k)⟩
  refine ⟨A,hA,K,hK,both,?_⟩
  intro a t ht hta
  have hratio : A*t < 1 := by
    have h := (lt_div_iff₀ hA).mp hta;linarith only [h,show A*t=t*A by ring]
  have geo := (summable_geometric_of_lt_one (mul_nonneg hA.le ht.le) hratio).mul_left K
  apply Summable.of_nonneg_of_le _ _ geo
  · intro k
    have hJ : 0 ≤ 1+Real.log ((k:ℝ)+1) := le_trans zero_le_one (vkLogOne (by simp))
    exact div_nonneg (mul_nonneg (both a k).1 (pow_nonneg ht.le _)) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hJ _))
  · intro k
    let m := ⌈5*(k:ℝ)/3⌉₊
    let P := 1+Real.log ((k:ℝ)+1)
    have hp : 0<P := lt_of_lt_of_le zero_lt_one (vkLogOne (by simp))
    have hf : 0<(m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    calc _ ≤ (K*(m.factorial:ℝ)*(A*P)^k)*t^k/((m.factorial:ℝ)*P^k) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (both a k).2 (pow_nonneg ht.le _)) (by positivity)
      _ = K*(A*t)^k := by rw [mul_pow,mul_pow];field_simp

-- Prove2me | solution 1 for GRH.cube_root_log_cutoff_for_moebius_prime_progression_errors
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T09:22:11.675569+00:00
-- url     : https://prove2.me/submissions/4f7c4aa4-16da-4c54-8550-79c7c243f1fc

import Definitions.hex_f8.hex_5d.Def_GRH_ExponentialMoebius
import Theorems.hex_49.hex_f1.Thm_SWPort_Davenport_siegel_walfisz_ap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset ArithmeticFunction GRH.LogarithmicMoebius GRH.LogMoments GRH.ExponentialMoebius
open scoped Classical

private theorem sc1 (n : ℕ) : 1 ≤ scale n := by
  unfold scale
  linarith [Real.log_nonneg (by simp : (1:ℝ) ≤ (n:ℝ)+1)]
private theorem r1 (n : ℕ) : 1 ≤ rootLog n :=
  Real.one_le_rpow (sc1 n) (by norm_num)
private theorem r0 (n : ℕ) : 0 < rootLog n := zero_lt_one.trans_le (r1 n)
private theorem rcube (n : ℕ) : rootLog n ^ 3 = scale n := by
  unfold rootLog
  rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans (sc1 n))]
  norm_num
private theorem rm {m n : ℕ} (h : m≤n) : rootLog m ≤ rootLog n := by
  apply Real.rpow_le_rpow (zero_le_one.trans (sc1 _)) _ (by norm_num)
  exact add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)) 1
private theorem wp (c : ℝ) (n : ℕ) : 0<damping c n := Real.exp_pos _
private theorem logDiv (n d : ℕ) (hd : 0<d) : scale n ≤ scale (n/d)+Real.log (d:ℝ) := by
  have hh := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (n/d))
  have e : (n:ℝ)+1 ≤ (((n/d : ℕ):ℝ)+1)*(d:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hh
  have hl := Real.log_le_log (by positivity) e
  rw [Real.log_mul (by positivity) (by exact_mod_cast hd.ne')] at hl
  unfold scale
  linarith
private theorem rootDiff (n d : ℕ) (dp : 0<d) :
    (rootLog n-rootLog (n/d))*(rootLog n)^2 ≤ Real.log (d:ℝ) := by
  let u := rootLog n
  let v := rootLog (n/d)
  have vu : v≤u := rm (Nat.div_le_self n d)
  have z := mul_nonneg (sub_nonneg.mpr vu) (add_nonneg (mul_nonneg (r0 n).le (r0 (n/d)).le) (sq_nonneg v))
  change (u-v)*u^2 ≤ _
  have cube : u^3 ≤ v^3+Real.log (d:ℝ) := by dsimp only [u,v];rw [rcube,rcube];exact logDiv n d dp
  change 0≤(u-v)*(u*v+v^2) at z
  nlinarith only [z,cube]
private theorem weighted_convolution (n : ℕ) (w : ℕ → ℝ) (f g : ArithmeticFunction ℝ) :
    (∑ k ∈ Ioc 0 n, w k * (f * g) k) =
    ∑ d ∈ Ioc 0 n, f d * ∑ e ∈ Ioc 0 (n / d), w (d * e) * g e := by
  classical
  let box := (Ioc 0 n) ×ˢ (Ioc 0 n)
  calc
    _ = ∑ k ∈ Ioc 0 n, ∑ p ∈ box, if p.1 * p.2 = k then
          w (p.1 * p.2) * (f p.1 * g p.2) else 0 := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hk0, hkn⟩ := mem_Ioc.mp hk
      rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_eq_prod_filter_of_le hk0.ne' hkn,
        mul_sum, ← sum_filter]
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]
    _ = ∑ p ∈ box, if p.1 * p.2 ≤ n then w (p.1 * p.2) * (f p.1 * g p.2) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      have hp' := mem_product.mp hp
      have hpos := Nat.mul_pos (mem_Ioc.mp hp'.1).1 (mem_Ioc.mp hp'.2).1
      simp [mem_Ioc, hpos]
    _ = _ := by
      rw [show box = _ from rfl, sum_product]
      refine sum_congr rfl fun d hd => ?_
      have hd0 := (mem_Ioc.mp hd).1
      rw [mul_sum]
      have heq : (Ioc 0 (n / d)) = (Ioc 0 n).filter (fun e => d * e ≤ n) := by
        ext e
        simp only [mem_Ioc, mem_filter]
        rw [Nat.le_div_iff_mul_le hd0, Nat.mul_comm e d]
        constructor
        · rintro ⟨he, h⟩
          exact ⟨⟨he, ((Nat.le_div_iff_mul_le hd0).mpr (by simpa [Nat.mul_comm] using h)).trans
            (Nat.div_le_self n d)⟩, h⟩
        · rintro ⟨⟨he, _⟩, h⟩
          exact ⟨he, h⟩
      rw [heq, sum_filter]
      apply sum_congr rfl
      intro e _
      dsimp only
      split_ifs <;> ring

private theorem harmonicTotal (m : ℕ) : ∑ d ∈ Ioc 0 m, 1/(d:ℝ) ≤ 2*Real.log ((m:ℝ)+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let j := (m:ℝ)+1
    have j1 : 1 ≤ j := by dsimp [j];linarith [Nat.cast_nonneg (α:=ℝ) m]
    have jp : 0 < j := zero_lt_one.trans_le j1
    have jpp : 0 < j+1 := by linarith
    have l := Real.log_le_sub_one_of_pos (div_pos jp jpp)
    rw [Real.log_div jp.ne' jpp.ne'] at l
    have b : 1/(j+1) ≤ Real.log (j+1)-Real.log j := by
      have e : j/(j+1)-1 = -(1/(j+1)) := by field_simp;ring
      linarith only [e,l]
    have e : 1/j ≤ 2*(1/(j+1)) := by field_simp;linarith
    have hi : Ioc 0 (m+1)=insert (m+1) (Ioc 0 m) := by ext n;simp;omega
    rw [hi,sum_insert (by simp),Nat.cast_add,Nat.cast_one]
    change 1/j + _ ≤ 2*Real.log (j+1)
    change _ ≤ 2*Real.log j at ih
    linarith only [ih,b,e]

private theorem window {c : ℝ} (hc : 0<c) (cs : c≤1/2) (n : ℕ) (big : 8≤rootLog n) : Window c n := by
  let u := rootLog n
  let Y := splitPoint n
  have up : 0<u := r0 n
  have u8 : 8≤u := big
  have npos : 0<n := by
    by_contra! h
    have z : n=0 := by omega
    subst n
    norm_num [rootLog,scale] at big
  have np : (0:ℝ)<n := by exact_mod_cast npos
  have n1 : (1:ℝ)≤n := by exact_mod_cast npos
  have f : (Y:ℝ)≤Real.exp (u^2) := Nat.floor_le (Real.exp_pos _).le
  have f' : Real.exp (u^2)<(Y:ℝ)+1 := Nat.lt_floor_add_one _
  have e := Real.add_one_le_exp (u^2)
  have y2 : 2≤Y := Nat.le_floor (by push_cast;nlinarith only [e,sq_nonneg (u-4),u8])
  have yp : 0<Y := by omega
  have y0 : (0:ℝ)<Y := by exact_mod_cast yp
  have loglo : u^2 ≤ Real.log ((Y:ℝ)+1) := by simpa using Real.log_le_log (Real.exp_pos _) f'.le
  have loghi : Real.log (Y:ℝ) ≤ u^2 := by simpa using Real.log_le_log y0 f
  have scN : scale n ≤ 2+Real.log (n:ℝ) := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<(n:ℝ)+1) (by linarith only [n1] : (n:ℝ)+1≤2*n)
    rw [Real.log_mul (by norm_num) np.ne'] at h
    unfold scale
    linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have lg : 2*u^2 ≤ Real.log (n:ℝ) := by
    have cube : u^3=scale n := rcube n
    nlinarith only [scN,cube,mul_nonneg (sub_nonneg.mpr u8) (sq_nonneg u),sq_nonneg (u-2),u8]
  have ee := Real.exp_le_exp.mpr lg
  rw [two_mul,Real.exp_add,Real.exp_log np] at ee
  have yy : Y*Y≤n := by exact_mod_cast (mul_le_mul f f (Nat.cast_nonneg _) (Real.exp_pos _).le).trans ee
  have cu : c*u+1≤u^2 := by nlinarith only [u8,mul_nonneg up.le (sub_nonneg.mpr cs),sq_nonneg (u-1)]
  have cmp := Real.exp_le_exp.mpr cu
  rw [Real.exp_add] at cmp
  have exp1 := Real.add_one_le_exp (1:ℝ)
  have cc : 1≤Real.exp (c*u) := Real.one_le_exp (mul_nonneg hc.le up.le)
  have wy : damping c n ≤ (Y:ℝ) := by
    change Real.exp (c*u) ≤ _
    nlinarith only [f',cmp,cc,mul_le_mul_of_nonneg_left exp1 (Real.exp_pos (c*u)).le]
  have d := rootDiff n Y yp
  have ru : u-rootLog (n/Y) ≤ 1 := le_of_mul_le_mul_right
    (by simpa only [one_mul] using d.trans loghi) (sq_pos_of_pos up)
  have wc : damping c n ≤ Real.exp 1*damping c (n/Y) := by
    rw [damping,damping,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left ru hc.le,cs]
  exact ⟨y2,yy,wy,loglo,loghi,wc⟩

private theorem mangoldtAverage (y : ℕ) (yp : 0<y) :
    ∑ e ∈ Ioc 0 y, vonMangoldt e/(e:ℝ) ≤ 2*Real.log (y:ℝ) := by
  have sum := weighted_convolution y (fun _ => 1) vonMangoldt (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  simp only [vonMangoldt_mul_zeta,one_mul,log_apply] at sum
  have inner (e : ℕ) :
      (∑ j ∈ Ioc 0 (y/e), (ArithmeticFunction.zeta : ArithmeticFunction ℝ) j) = ((y/e:ℕ):ℝ) := by
    calc
      _ = ∑ _j ∈ Ioc 0 (y/e), (1:ℝ) := by
        apply sum_congr rfl;intro j hj;simp [(mem_Ioc.mp hj).1.ne']
      _ = _ := by simp
  simp_rw [inner] at sum
  have logCap : (∑ j ∈ Ioc 0 y, Real.log (j:ℝ)) ≤ (y:ℝ)*Real.log y := by
    calc
      _ ≤ ∑ _j ∈ Ioc 0 y, Real.log (y:ℝ) := sum_le_sum (fun j h => Real.log_le_log (by exact_mod_cast (mem_Ioc.mp h).1) (by exact_mod_cast (mem_Ioc.mp h).2))
      _ = _ := by simp
  apply le_of_mul_le_mul_right _ (by exact_mod_cast yp : (0:ℝ)<y)
  rw [sum_mul]
  have lim (e : ℕ) (he : e ∈ Ioc 0 y) :
      vonMangoldt e/(e:ℝ)*y ≤ 2*(vonMangoldt e*((y/e:ℕ):ℝ)) := by
    have h := mem_Ioc.mp he
    have m1 : (1:ℝ) ≤ ((y/e:ℕ):ℝ) := by exact_mod_cast Nat.div_pos h.2 h.1
    have ep : (0:ℝ)<e := by exact_mod_cast h.1
    have fy : (y:ℝ) ≤ (((y/e:ℕ):ℝ)+1)*e := by exact_mod_cast ((Nat.div_lt_iff_lt_mul h.1).mp (Nat.lt_succ_self (y/e))).le
    have t : (y:ℝ)/e ≤ 2*((y/e:ℕ):ℝ) := (div_le_iff₀ ep).mpr
      (by nlinarith only [fy,mul_le_mul_of_nonneg_right m1 ep.le])
    calc
      _ = vonMangoldt e*((y:ℝ)/e) := by ring
      _ ≤ vonMangoldt e*(2*((y/e:ℕ):ℝ)) := mul_le_mul_of_nonneg_left t vonMangoldt_nonneg
      _ = _ := by ring
  have a := sum_le_sum lim
  rw [←mul_sum,←sum] at a
  linarith only [a,logCap]

private theorem envelope (A : ℕ) (ap : 0<A) : ∃ c : ℝ, 0<c ∧ c≤1/2 ∧ ∃ P : ℝ, 0≤P ∧
    ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (n : ℕ), 8≤rootLog n → (q:ℝ) ≤ rootLog n^(2*A) →
      (∑ d ∈ Ioc 0 (n/splitPoint n),
        |psi (divided a d : ZMod q) (n/d)-(n:ℝ)/d/q.totient|) * damping c n ≤ P*n := by
  obtain ⟨b,K,bp,kp,sw⟩ := SWPort.Davenport.siegel_walfisz_ap (A:ℝ) (by exact_mod_cast ap)
  let c := min (1/2) (b/2)
  have cp : 0<c := lt_min (by norm_num) (by linarith)
  have c1 : c≤1/2 := min_le_left .. 
  have cb : c≤b/2 := min_le_right ..
  let P := 4*K*(6/c^3)+1
  refine ⟨c,cp,c1,P,by dsimp [P];positivity,?_⟩
  intro q _ a n big qcap
  let u := rootLog n
  let Y := splitPoint n
  let D := n/Y
  have g := window cp c1 n big
  have yp : 0<Y := by have := g.two_le;change 2≤Y at this;omega
  have up : 0<u := r0 n
  have dp (d : ℕ) (hd : d ∈ Ioc 0 D) : Y ≤ n/d :=
    (Nat.le_div_iff_mul_le (mem_Ioc.mp hd).1).mpr (by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le yp).mp (mem_Ioc.mp hd).2)
  let error := fun d : ℕ => |psi (divided a d : ZMod q) (n/d)-(n:ℝ)/d/q.totient|
  have row (d : ℕ) (hd : d ∈ Ioc 0 D) :
      error d*damping c n ≤ (2*K*n*Real.exp (-(c*u)))*(1/(d:ℝ))+damping c n := by
    let m := n/d
    let unit := divided a d
    let x := (n:ℝ)/d
    let l := Real.log ((m:ℝ)+1)
    have ym : Y≤ m := dp d hd
    have m1 : 1≤ m := yp.trans_le ym
    have mp : (1:ℝ)≤ m := by exact_mod_cast m1
    have d0 : (0:ℝ)<d := by exact_mod_cast (mem_Ioc.mp hd).1
    have log0 : u^2≤l := g.log_lower.trans (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right ym 1))
    have lp : 0≤l := (sq_nonneg u).trans log0
    have lu : u≤Real.sqrt l := by nlinarith only [log0,Real.sq_sqrt lp,Real.sqrt_nonneg l,up]
    have hq : (q:ℝ)≤l^A := qcap.trans (by
      change u^(2*A)≤l^A
      rw [pow_mul];exact pow_le_pow_left₀ (sq_nonneg u) log0 A)
    have hu := (ZMod.isUnit_iff_coprime (unit:ZMod q).val q).mp (by simpa only [ZMod.natCast_zmod_val] using unit.isUnit)
    have h := sw (m+1) q (unit:ZMod q).val (by omega) (NeZero.pos q)
      (by simpa only [Real.rpow_natCast,Nat.cast_add,Nat.cast_one] using hq) hu
    have e : SWPort.Davenport.psiAP (m+1) q (unit:ZMod q).val = psi (unit:ZMod q) m := by
      unfold SWPort.Davenport.psiAP psi
      rw [show range (m+1)=insert 0 (Ioc 0 m) by ext j;simp,sum_insert (by simp)]
      simp
    rw [e,Nat.cast_add,Nat.cast_one] at h
    have pos := wp c n
    have save : Real.exp (-b*Real.sqrt l)*damping c n ≤ Real.exp (-(c*u)) := by
      rw [damping,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change -b*Real.sqrt l+c*u ≤ -(c*u)
      nlinarith only [mul_le_mul_of_nonneg_left lu bp.le,mul_nonneg (sub_nonneg.mpr cb) up.le]
    have mx : (m:ℝ)≤x := Nat.cast_div_le
    have xm : x ≤ (m:ℝ)+1 := (div_le_iff₀ d0).mpr (by exact_mod_cast ((Nat.div_lt_iff_lt_mul (mem_Ioc.mp hd).1).mp (Nat.lt_succ_self (n/d))).le)
    have ph : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    have roundBound : |((m:ℝ)+1)/q.totient-x/q.totient| ≤ 1 := by
      rw [←sub_div,abs_div,abs_of_nonneg (by linarith : 0≤(m:ℝ)+1-x),abs_of_nonneg (Nat.cast_nonneg _)]
      exact (div_le_one₀ (by linarith)).mpr (by linarith)
    have tri := abs_sub_le (psi (unit:ZMod q) m) (((m:ℝ)+1)/q.totient) (x/q.totient)
    have hh := mul_le_mul_of_nonneg_right (tri.trans (add_le_add h roundBound)) pos.le
    have cap := mul_le_mul_of_nonneg_left save (mul_nonneg kp.le (by positivity : 0≤(m:ℝ)+1))
    have hxx := mul_le_mul_of_nonneg_right (by linarith : (m:ℝ)+1≤2*x) (mul_nonneg kp.le (Real.exp_pos (-(c*u))).le)
    change |psi (unit:ZMod q) m-x/q.totient| *damping c n ≤ _
    change _ ≤ (K*((m:ℝ)+1)*Real.exp (-b*Real.sqrt l)+1)*damping c n at hh
    calc
      _ ≤ 2*K*x*Real.exp (-(c*u))+damping c n := by nlinarith only [hh,cap,hxx]
      _ = _ := by dsimp only [x];ring
  have total := sum_le_sum row
  rw [←sum_mul,sum_add_distrib,←mul_sum] at total
  simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at total
  have dn : D≤n := Nat.div_le_self n Y
  have inv : (∑ d ∈ Ioc 0 D, 1/(d:ℝ)) ≤ 2*u^3 := (harmonicTotal D).trans (by
    have lg := Real.log_le_log (by positivity : (0:ℝ)<(D:ℝ)+1) (show (D:ℝ)+1≤(n:ℝ)+1 by exact_mod_cast Nat.add_le_add_right dn 1)
    dsimp only [u];rw [rcube];unfold scale;linarith)
  have roundTotal : (D:ℝ)*damping c n ≤ n := (mul_le_mul_of_nonneg_left g.weight_le (Nat.cast_nonneg (α:=ℝ) D)).trans
    (by exact_mod_cast Nat.div_mul_le_self n Y)
  have fact := (div_le_iff₀ (by norm_num : (0:ℝ)<(3:ℕ).factorial)).mp
    (Real.pow_div_factorial_le_exp (c*u) (mul_nonneg cp.le up.le) 3)
  norm_num at fact
  have poly : Real.exp (-(c*u))*u^3 ≤ 6/c^3 := by
    rw [Real.exp_neg,inv_mul_eq_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos cp _)).mpr
    nlinarith only [fact]
  have cap := mul_le_mul_of_nonneg_left inv (show 0≤2*K*n*Real.exp (-(c*u)) by positivity)
  dsimp only [P]
  change (∑ d ∈ Ioc 0 D, error d)*damping c n ≤ _
  nlinarith only [total,cap,roundTotal,mul_le_mul_of_nonneg_left poly (by positivity : 0≤4*K*(n:ℝ))]

theorem solution :
    (∀ (c : ℝ), 0<c → c≤1/2 → ∀ n : ℕ, 8≤rootLog n → Window c n) ∧
    (∀ y : ℕ, 0<y → (∑ e ∈ Ioc 0 y, ArithmeticFunction.vonMangoldt e/(e:ℝ)) ≤ 2*Real.log y) ∧
    (∀ A : ℕ, 0<A → ∃ c : ℝ, 0<c ∧ c≤1/2 ∧ ∃ P : ℝ, 0≤P ∧
      ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (n : ℕ), 8≤rootLog n → (q:ℝ) ≤ rootLog n^(2*A) →
        (∑ d ∈ Ioc 0 (n/splitPoint n), |psi (divided a d : ZMod q) (n/d)-(n:ℝ)/d/q.totient|) *
          damping c n ≤ P*n) := by
  exact ⟨fun _ hp hs n h => window hp hs n h,mangoldtAverage,envelope⟩

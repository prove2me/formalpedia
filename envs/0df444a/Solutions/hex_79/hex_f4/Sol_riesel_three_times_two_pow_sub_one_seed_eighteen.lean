-- Prove2me | solution 1 for riesel_three_times_two_pow_sub_one_seed_eighteen
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T03:01:38.299317+00:00
-- url     : https://prove2.me/submissions/11349f72-d0f6-434d-9083-280170c28bc0

import Mathlib

namespace HilbertSeed
private abbrev A (q : ℕ) := QuadraticAlgebra (ZMod q) 1 1
private def phi (q : ℕ) : A q := QuadraticAlgebra.omega
private theorem rel (q : ℕ) : phi q ^ 2=1+phi q := by
  simp [phi,pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
private theorem normphi (q : ℕ) : phi q*(1-phi q) = -1 := by
  linear_combination -(rel q)
private theorem units2 {q : ℕ} [Fact q.Prime] (hq : q≠2) : IsUnit (2:A q) := by
  have hz : (2:ZMod q)≠0 := by
    have d : ¬q∣2 := fun e=>hq ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp e)
    exact fun e=> d ((ZMod.natCast_eq_zero_iff 2 q).mp e)
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hz).map (algebraMap (ZMod q) (A q))
private theorem frob {q : ℕ} [Fact q.Prime] (hq : q≠2) :
    (legendreSym q 5=1 → phi q ^ q=phi q) ∧
    (legendreSym q 5= -1 → phi q ^ q=1-phi q) := by
  let f:=algebraMap (ZMod q) (A q)
  letI : CharP (A q) q := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective q
  let w := 2*phi q-1
  have sq : w^2=5 := by dsimp [w];linear_combination 4*rel q
  have odd := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : q.Prime)).mpr hq
  have red : w^q = (f ((legendreSym q 5 : ℤ) : ZMod q))*w := by
    conv_lhs => arg 2; rw [show q=2*(q/2)+1 by omega]
    rw [pow_succ,pow_mul,sq,legendreSym.eq_pow,map_pow]
    norm_num [f]
    rw [map_ofNat]
  have two : (2:A q)^q=2 := by
    have z:=congrArg f (ZMod.pow_card (2:ZMod q));simpa only [map_pow,map_ofNat] using z
  have wq : w^q=2*(phi q)^q-1 := by
    dsimp [w];rw [sub_pow_char,mul_pow,two,one_pow]
  rw [wq] at red
  constructor <;> intro h <;> rw [h] at red <;> simp [f,w] at red <;>
    apply (units2 hq).mul_left_cancel <;> linear_combination red
private theorem br (q : ℕ) :
    (phi q)^6*(1-phi q)^6=1 ∧ (phi q)^6+(1-phi q)^6=18 := by
  constructor
  · rw [←mul_pow,normphi];norm_num
  · linear_combination (rel q)*(2*phi q^4-4*phi q^3+13*phi q^2-11*phi q+17)
private theorem iterate_trace {R : Type*} [CommRing R] (x y : R) (h : x*y=1) (j : ℕ) :
    ((fun t : R => t^2-2)^[j]) (x+y)=x^(2^j)+y^(2^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ 2 j, pow_mul,pow_mul]
    have e : x^(2^j)*y^(2^j)=1 := by rw [← mul_pow,h,one_pow]
    linear_combination 2*e
private theorem mapiter {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (j : ℕ) (x : R) :
    f (((fun t : R => t^2-2)^[j]) x)=((fun t : S => t^2-2)^[j]) (f x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',map_sub,map_pow,map_ofNat,ih]
private theorem tracezero {q j : ℕ} :
    ((fun t : ZMod q => t^2-2)^[j]) 18=0 ↔ ((phi q)^6)^(2^(j+1))= -1 := by
  let f:=algebraMap (ZMod q) (A q)
  rw [←(show Function.Injective f from QuadraticAlgebra.algebraMap_injective).eq_iff,map_zero,mapiter,map_ofNat,
      ←(br q).2,iterate_trace _ _ (br q).1,pow_succ 2 j, pow_mul]
  set x:=((phi q)^6)^(2^j)
  set y:=((1-phi q)^6)^(2^j)
  have e : x*y=1 := by dsimp [x,y];rw [←mul_pow,(br q).1,one_pow]
  constructor
  · intro h
    linear_combination x*h-e
  · intro h
    linear_combination y*h-x*e
private theorem fifth {s : ℕ} (hs : 2 ≤ s) (hr : s%4=0 ∨ s%4=3) :
    (3*2^s-1)%5=2 ∨ (3*2^s-1)%5=3 := by
  have step : 2^4%5=1 := by decide
  have a : 2^s%5=2^(s%4)%5 := by
    conv_lhs => rw [←Nat.mod_add_div s 4,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^4),step,one_pow]
    simp
  have o : 0<2^s := by positivity
  rcases hr with h|h <;> rw [h] at a <;> norm_num at a <;> omega
private theorem negfive {q : ℕ} [Fact q.Prime] (hq : q≠2) (h : q%5=2 ∨ q%5=3) :
    legendreSym q 5= -1 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have qr := legendreSym.quadratic_reciprocity_one_mod_four (by decide : 5%4=1) hq
  change legendreSym q (5:ℤ) = legendreSym 5 q at qr
  rw [qr,legendreSym.eq_neg_one_iff']
  have k : (q : ZMod 5)=(q%5 : ℕ) := by simp
  rw [k]
  rcases h with z|z <;> rw [z] <;> decide
private theorem prime_forward {s P : ℕ} (hs : 3 ≤ s) (form : P=3*2^s-1) (pp : P.Prime)
    (cl : P%5=2 ∨ P%5=3) : ((fun t : ZMod P => t^2-2)^[s-2]) 18=0 := by
  letI : Fact P.Prime := ⟨pp⟩
  have hs2 := Nat.pow_le_pow_right (by decide : 0<2) hs
  have odd : P≠2 := by omega
  have zz := (frob odd).2 (negfive odd cl)
  have z : (phi P)^(P+1)= -1 := by rw [pow_succ,zz,mul_comm,normphi]
  rw [tracezero,←pow_mul]
  convert z using 2
  have e : s=(s-2+1)+1 := by omega
  have t := congrArg (fun a : ℕ=>2^a) e
  change 2^s=2^((s-2+1)+1) at t
  rw [pow_succ] at t
  omega
private theorem divbound {s P q : ℕ} (hs : 3 ≤ s) (form : P=3*2^s-1)
    (qq : q.Prime) (d : q∣P) (cl : P%5=2 ∨ P%5=3)
    (zero : ((fun t : ZMod P => t^2-2)^[s-2]) 18=0) : 2^s≤q+1 := by
  letI : Fact q.Prime:=⟨qq⟩
  have p2 : 2∣2^s := dvd_pow_self _ (by omega)
  have odd : q≠2 := by rintro rfl;omega
  have nq5 : q≠5 := by rintro rfl;omega
  have z5 : (5:ZMod q)≠0 := by
    have nd : ¬q∣5 := fun h=>nq5 ((Nat.prime_dvd_prime_iff_eq qq (by decide)).mp h)
    exact fun e=>nd ((ZMod.natCast_eq_zero_iff 5 q).mp e)
  have g:=congrArg (ZMod.castHom d (ZMod q)) zero
  rw [mapiter,map_ofNat,map_zero,tracezero] at g
  set x := (phi q)^6
  have hm : (-1:A q)≠1 := by
    intro hh
    have u : (2:A q)=0 := by linear_combination -hh
    exact (units2 odd).ne_zero u
  have ex : s=s-2+1+1 := by omega
  have full : x^(2^((s-2+1)+1))=1 := by
    rw [pow_succ 2,pow_mul];change (((phi q)^6)^(2^(s-2+1)))^2=1;rw [g];norm_num
  have ord := orderOf_eq_prime_pow (x:=x) (p:=2) (n:=s-2+1) (by simpa only [x,g] using hm) full
  rw [←ex] at ord
  have symb:=legendreSym.eq_one_or_neg_one (p:=q) (a:=5) (by exact_mod_cast z5)
  rcases symb with h|h
  · have fro := (frob odd).1 h
    have xq : x^q=x := by dsimp [x];rw [←pow_mul,Nat.mul_comm 6,pow_mul,fro]
    have one : x^(q-1)=1 := by
      have u : IsUnit x := IsUnit.of_mul_eq_one _ (br q).1
      apply u.mul_right_cancel
      rw [one_mul,←pow_succ,show q-1+1=q by have:=qq.pos;omega,xq]
    have dv:=orderOf_dvd_of_pow_eq_one one
    rw [ord] at dv;have := Nat.le_of_dvd (by have:=qq.two_le;omega : 0<q-1) dv;omega
  · have fro := (frob odd).2 h
    have one : x^(q+1)=1 := by
      dsimp [x];rw [←pow_mul,Nat.mul_comm 6,pow_mul,pow_succ (phi q) q,fro,mul_comm,normphi];norm_num
    have dv:=orderOf_dvd_of_pow_eq_one one
    rw [ord] at dv;exact Nat.le_of_dvd (by omega) dv
end HilbertSeed

theorem solution (s : ℕ) (hs : 3 ≤ s) (hc : s%4=0 ∨ s%4=3) :
    let P := 3*2^s-1
    P.Prime ↔ ((fun x : ZMod P => x^2-2)^[s-2]) 18=0 := by
  let P:=3*2^s-1
  have cl := HilbertSeed.fifth (by omega : 2 ≤ s) hc
  constructor
  · exact fun pp=>HilbertSeed.prime_forward hs rfl pp cl
  · intro zero
    by_contra h
    have two:=Nat.pow_le_pow_right (by decide : 0<2) hs
    have pos : 1<P := by dsimp [P];omega
    have b:=HilbertSeed.divbound hs (P:=P) rfl (Nat.minFac_prime (by omega)) (Nat.minFac_dvd P) cl zero
    have sq:=Nat.minFac_sq_le_self (by omega : 0<P) h
    have m : 2^s-1≤P.minFac := by omega
    have ww:=Nat.pow_le_pow_left m 2
    have ed : 2^s-1+1=2^s := by omega
    change P.minFac^2≤3*2^s-1 at sq
    have bnd : 3*2^s≤P.minFac^2 := by
      have mm : 7≤P.minFac := by omega
      have lin : 3*(P.minFac+1)≤P.minFac^2 := by nlinarith [Nat.mul_le_mul mm (show 1≤P.minFac by omega)]
      omega
    omega

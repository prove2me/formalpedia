-- Prove2me | solution 1 for DynApproxIdx.Main.native_compute_factorial_dyadic_quantum
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:24:16.125497+00:00
-- url     : https://prove2.me/submissions/6bd1c06d-b76e-4fce-b8dd-7d9cdba42eb2

import Definitions.hex_54.hex_63.Def_DynApproxIdx_Main_NativeDyadicQuantum

open DynApproxIdx.Main DynApproxIdx.Main.NativeDyadicQuantum DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem roundBounds (f i : ℕ) (rate : 2*i ≤ f) :
    f^i ≤ rounded f i*i.factorial ∧ (rounded f i+1)*i.factorial ≤ 2*f^i := by
  induction i with
  | zero => simp [rounded]
  | succ i ih =>
    obtain ⟨lo,hi⟩:=ih (by omega)
    let cur:=f*rounded f i
    let val:=(cur+i)/(i+1)
    have hv : rounded f (i+1)=val := rfl
    have d := Nat.div_add_mod (cur+i) (i+1)
    change (i+1)*val+(cur+i)%(i+1)=cur+i at d
    have m := Nat.mod_lt (cur+i) (show 0 < i+1 by omega)
    have roundedUp : cur ≤ val*(i+1) := by rw [Nat.mul_comm];omega
    have roundedDown : (val+1)*(i+1) ≤ f*(rounded f i+1) := by
      have q := Nat.div_mul_le_self (cur+i) (i+1)
      change val*(i+1) ≤ cur+i at q
      calc
        (val+1)*(i+1)=val*(i+1)+(i+1) := by ring
        _ ≤ cur+i+(i+1) := Nat.add_le_add_right q _
        _ ≤ cur+f := by omega
        _ = f*(rounded f i+1) := by unfold cur;ring
    rw [hv,pow_succ,Nat.factorial_succ]
    constructor
    · calc
        f^i*f ≤ (rounded f i*i.factorial)*f := Nat.mul_le_mul_right _ lo
        _ = cur*i.factorial := by unfold cur;ring
        _ ≤ (val*(i+1))*i.factorial := Nat.mul_le_mul_right _ roundedUp
        _ = _ := by ring
    · calc
        (val+1)*((i+1)*i.factorial) = ((val+1)*(i+1))*i.factorial := by ring
        _ ≤ (f*(rounded f i+1))*i.factorial := Nat.mul_le_mul_right _ roundedDown
        _ = f*((rounded f i+1)*i.factorial) := by ring
        _ ≤ f*(2*f^i) := Nat.mul_le_mul_left _ hi
        _ = 2*(f^i*f) := by ring

private theorem scaleBounds (A s k : ℕ) (hA : 2 ≤ A) (hk : 1 ≤ k) (sk : 2^k ≤ s) :
    let L:=Real.logb 2 s
    let h:=Nat.clog 2 s
    (rounded (A*h) k : ℝ) ≤ 2*((2*(A : ℝ))^k*L^k/(k.factorial : ℝ)) ∧
    ∀j ≤ k,rounded (A*h) j+1 ≤ 2*s^(4*A) := by
  intro L h
  have twoS : 2 ≤ s := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans sk
  have hpos : 0 < h := Nat.clog_pos (by decide) (by omega)
  have kh : k ≤ h := (Nat.le_log_of_pow_le (by decide) sk).trans (Nat.log_le_clog _ _)
  have rate : 2*h ≤ A*h := Nat.mul_le_mul_right _ hA
  have L1 : 1 ≤ L := by
    calc 1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
         _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast twoS)
  have logUpper : (h : ℝ) ≤ 2*L := by
    change (Nat.clog 2 s : ℝ) ≤ 2*L
    rw [←Real.natCeil_logb_natCast]
    change (⌈L⌉₊ : ℝ) ≤ 2*L
    have bound := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
    linarith only [bound,L1]
  have ratio (j : ℕ) (hj : j ≤ k) : (rounded (A*h) j+1 : ℝ) ≤ 2*((A : ℝ)*(h : ℝ))^j/(j.factorial : ℝ) := by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast (roundBounds (A*h) j (by omega)).2
  constructor
  · have hh : (A : ℝ)*(h : ℝ)≤(2*A)*L := by
      calc _ ≤ (A : ℝ)*(2*L) := mul_le_mul_of_nonneg_left logUpper (by positivity)
           _ = _ := by ring
    have num := pow_le_pow_left₀ (by positivity : 0≤(A : ℝ)*(h : ℝ)) hh k
    have up := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left num (show (0:ℝ)≤2 by positivity))
      (show 0≤(k.factorial : ℝ) by positivity)
    have ran : (rounded (A*h) k : ℝ)≤(rounded (A*h) k+1 : ℝ) := le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ _ := ran
      _ ≤ _ := ratio k le_rfl
      _ ≤ 2*((2*(A : ℝ))*L)^k/(k.factorial : ℝ) := up
      _ = _ := by rw [mul_pow,mul_div_assoc]
  · intro j hj
    have lessS : 2^h ≤ s^2 := by
      have small : 2^(h-1) < s := Nat.pow_pred_clog_lt_self (by decide) (by omega)
      have pred : h=h-1+1 := by omega
      calc
        2^h=2^(h-1)*2 := by rw [←pow_succ,←pred]
        _ ≤ s*2 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ s^2 := by rw [pow_two];exact Nat.mul_le_mul_left _ twoS
    have expBound : Real.exp ((A : ℝ)*(h : ℝ))≤ (s : ℝ)^(4*A) := by
      have e : Real.exp 1≤(2:ℝ)^2 := by linarith [Real.exp_one_lt_d9]
      have hNat : (A : ℝ)*(h : ℝ)=((A*h : ℕ) : ℝ)*1 := by push_cast;ring
      rw [hNat,Real.exp_nat_mul]
      calc
        _ ≤ ((2:ℝ)^2)^(A*h) := pow_le_pow_left₀ (Real.exp_nonneg _) e _
        _ = ((2:ℝ)^h)^(2*A) := by rw [←pow_mul,←pow_mul];congr 1;ring
        _ ≤ ((s:ℝ)^2)^(2*A) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast lessS) _
        _ = _ := by rw [←pow_mul];congr 1;omega
    have e := Real.pow_div_factorial_le_exp ((A : ℝ)*(h : ℝ)) (by positivity) j
    have m := mul_le_mul_of_nonneg_left (e.trans expBound) (show (0:ℝ) ≤ 2 by positivity)
    have bound : (rounded (A*h) j : ℝ)+1 ≤ 2*(s : ℝ)^(4*A) :=
      (ratio j hj).trans (by simpa only [mul_div_assoc] using m)
    exact_mod_cast bound

private theorem runLoop (R f k : ℕ) (room : 1 < R) (free : f < R) (stepsFit : k+2 < R)
    (vals : ∀j ≤ k,rounded f j < R) :
    ∀ n j (s : NatState),j+n=k → s.mem 0=k → s.mem 20=j+1 → s.mem 21=rounded f j → s.mem 22=f →
      ∃ (d : NatState),BEval R loop s (3*n+1) d ∧ d.mem 21=rounded f k ∧
        d.input=s.input ∧ d.output=s.output ∧ ∀i,i ≠ 20 → i ≠ 21 → d.mem i=s.mem i := by
  intro n
  induction n with
  | zero =>
    intro j s size r0 r20 r21 r22
    have equal : j=k := by omega
    subst j
    have guards : (reg 20).small R s.mem ∧ (reg 0+1).small R s.mem :=
      ⟨⟨.inl (by decide),by rw [r20];omega⟩,⟨.inl (by decide),by rw [r0];omega⟩,room⟩
    refine ⟨s,?_,r21,rfl,rfl,fun _ _ _=>rfl⟩
    apply Executes.stop guards
    change s.mem 0+1 ≤ s.mem 20
    rw [r0,r20]
  | succ n ih =>
    intro j s size r0 r20 r21 r22
    have jk : j < k := by omega
    have expr : (((reg 22*reg 21+reg 20-1)/reg 20) : Expr).eval s.mem=rounded f (j+1) := by
      change (s.mem 22*s.mem 21+s.mem 20-1)/s.mem 20=_
      rw [r22,r21,r20,rounded,←Nat.add_assoc,Nat.add_sub_cancel]
    let a:=s.put 21 (rounded f (j+1))
    have sameA (i : ℕ) (ne : i ≠ 21) : a.mem i=s.mem i := by simp [a,NatState.put,Function.update_of_ne ne]
    have a21 : a.mem 21=rounded f (j+1) := by simp [a,NatState.put]
    have setVal : BEval R (.set 21 ((reg 22*reg 21+reg 20-1)/reg 20)) s 1 a := by
      change BEval R (.set 21 ((reg 22*reg 21+reg 20-1)/reg 20)) s 1 (s.put 21 (rounded f (j+1)))
      rw [←expr]
      have f22 : (reg 22).small R s.mem := ⟨.inl (by decide),r22.symm ▸ free⟩
      have v21 : (reg 21).small R s.mem := ⟨.inl (by decide),r21.symm ▸ vals j (by omega)⟩
      have p20 : (reg 20).small R s.mem := ⟨.inl (by decide),by rw [r20];omega⟩
      exact .set ⟨⟨⟨⟨f22,v21⟩,p20⟩,room⟩,p20⟩
    let b:=a.put 20 (j+1+1)
    have setPos : BEval R (.set 20 (reg 20+1)) a 1 b := by
      have value : (reg 20+1).eval a.mem=j+1+1 := by
        change a.mem 20+1=j+1+1
        rw [sameA _ (by decide),r20]
      change BEval R (.set 20 (reg 20+1)) a 1 (a.put 20 (j+1+1))
      rw [←value]
      exact .set ⟨⟨.inl (by decide),by rw [sameA _ (by decide),r20];omega⟩,room⟩
    have b20 : b.mem 20=j+1+1 := by simp [b,NatState.put]
    have sameB (i : ℕ) (ne : i ≠ 20) : b.mem i=a.mem i := by simp [b,NatState.put,Function.update_of_ne ne]
    obtain ⟨d,running,d21,di,doo,heap⟩:=ih (j+1) b (by omega)
      ((sameB _ (by decide)).trans ((sameA _ (by decide)).trans r0)) b20
      ((sameB _ (by decide)).trans a21) ((sameB _ (by decide)).trans ((sameA _ (by decide)).trans r22))
    have guards : (reg 20).small R s.mem ∧ (reg 0+1).small R s.mem :=
      ⟨⟨.inl (by decide),by rw [r20];omega⟩,⟨.inl (by decide),by rw [r0];omega⟩,room⟩
    have test : (reg 20).eval s.mem < (reg 0+1).eval s.mem := by
      change s.mem 20 < s.mem 0+1
      rw [r0,r20];omega
    have exec := Executes.more guards test (show BEval R advance s (1+1) b from .seq setVal setPos) running
    refine ⟨d,?_,d21,di,doo,fun i n20 n21=>(heap i n20 n21).trans ((sameB i n20).trans (sameA i n21))⟩
    rw [show 3*(n+1)+1=1+(1+1)+(3*n+1) by omega]
    exact exec

theorem solution : NativeDyadicQuantum.Spec := by
  refine ⟨⟨roundBounds,scaleBounds⟩,?_,?_⟩
  · intro R A h k s room baseFit logFit factorFit stepsFit vals r0 r3
    let a:=s.put 20 1
    let b:=a.put 21 1
    let c:=b.put 22 (A*h)
    have prepA : BEval R (.set 20 1) s 1 a := .set room
    have prepB : BEval R (.set 21 1) a 1 b := .set room
    have prepC : BEval R (.set 22 (.lit A*reg 3)) b 1 c := by
      have h3 : b.mem 3=h := by simpa [b,a,NatState.put] using r3
      have eq : ((.lit A : Expr)*reg 3).eval b.mem=A*h := by change A*b.mem 3=A*h;rw [h3]
      change BEval R (.set 22 (.lit A*reg 3)) b 1 (b.put 22 (A*h))
      rw [←eq]
      exact .set ⟨baseFit,.inl (by decide),h3.symm ▸ logFit⟩
    have prep : BEval R (FixedScaleController.setAll [(20,1),(21,1),(22,.lit A*reg 3)]) s 3 c :=
      .seq prepA (.seq prepB (.seq prepC (.skip _)))
    have c0 : c.mem 0=k := by simpa [c,b,a,NatState.put] using r0
    have c20 : c.mem 20=0+1 := by simp [c,b,a,NatState.put]
    have c21 : c.mem 21=rounded (A*h) 0 := by simp [c,b,a,NatState.put,rounded]
    have c22 : c.mem 22=A*h := by simp [c,NatState.put]
    obtain ⟨d,run,endAt,di,doo,heap⟩:=runLoop R (A*h) k room factorFit stepsFit vals k 0 c (by omega) c0 c20 c21 c22
    refine ⟨d,?_,endAt,di,doo,?_⟩
    · rw [show 3*k+4=3+(3*k+1) by omega]
      exact .seq prep run
    · intro i miss
      simp [regs] at miss
      rcases miss with ⟨p,q,r⟩
      exact (heap i p q).trans (by simp [c,b,a,NatState.put,Function.update_of_ne p,Function.update_of_ne q,Function.update_of_ne r])
  · intro A
    dsimp [program,FixedScaleController.setAll,loop,advance,Cmd.room,Expr.need]
    decide

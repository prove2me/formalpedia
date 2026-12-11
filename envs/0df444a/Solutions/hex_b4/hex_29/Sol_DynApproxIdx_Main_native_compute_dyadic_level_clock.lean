-- Prove2me | solution 1 for DynApproxIdx.Main.native_compute_dyadic_level_clock
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:54:39.035395+00:00
-- url     : https://prove2.me/submissions/ca714fb7-ab1c-4c1a-8fe3-bd03d183b9c8

import Definitions.hex_cf.hex_00.Def_DynApproxIdx_Main_NativeDyadicLevelClock

open DynApproxIdx.Main DynApproxIdx.Main.NativeDyadicLevelClock DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]

theorem solution : NativeDyadicLevelClock.Spec := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R n width s small pos wFit nFit r40 r41
    let a:=s.put 43 (born n width)
    let b:=a.put 44 (mature n width)
    let c:=b.put 45 (coarse n width)
    let d:=c.put 46 (launch n width)
    have room (u : NatState) (u40 : u.mem 40=n) (u41 : u.mem 41=width) :
        (reg 40).small R u.mem ∧ (reg 41).small R u.mem :=
      ⟨⟨.inl (by decide),u40.symm ▸ (by omega : n<R)⟩,.inl (by decide),u41.symm ▸ wFit⟩
    have step1 : BEval R (.set 43 (reg 40/reg 41)) s 1 a := by
      have val : (reg 40/reg 41).eval s.mem=born n width := by change s.mem 40/s.mem 41=_;rw [r40,r41];rfl
      change BEval R (.set 43 _) s 1 (s.put 43 (born n width))
      rw [←val];exact .set (room s r40 r41)
    have a43 := updateAt s 43 (born n width)
    have qFit : born n width<R := (Nat.div_le_self n width).trans_lt (by omega)
    have step2 : BEval R (.set 44 (reg 43-2)) a 1 b := by
      have val : (reg 43-2).eval a.mem=mature n width := by change a.mem 43-2=_;rw [a43];rfl
      change BEval R (.set 44 _) a 1 (a.put 44 (mature n width))
      rw [←val]
      exact .set ⟨⟨.inl (by decide),a43.symm ▸ qFit⟩,small⟩
    have keepB (j : ℕ) (ne : j≠44) (nj : j≠43) : b.mem j=s.mem j :=
      (updateAway _ _ _ _ ne).trans (updateAway _ _ _ _ nj)
    have b40 := (keepB 40 (by decide) (by decide)).trans r40
    have b41 := (keepB 41 (by decide) (by decide)).trans r41
    have step3 : BEval R (.set 45 (2*(reg 40/(2*reg 41)-2))) b 1 c := by
      have val : (2*(reg 40/(2*reg 41)-2)).eval b.mem=coarse n width := by
        change 2*(b.mem 40/(2*b.mem 41)-2)=_
        rw [b40,b41];rfl
      change BEval R (.set 45 _) b 1 (b.put 45 (coarse n width))
      rw [←val]
      obtain ⟨a1,a2⟩:=room b b40 b41
      exact .set ⟨small,⟨⟨a1,small,a2⟩,small⟩⟩
    have c40 : c.mem 40=n := (updateAway b 45 40 _ (by decide)).trans b40
    have c41 : c.mem 41=width := (updateAway b 45 41 _ (by decide)).trans b41
    have c43 : c.mem 43=born n width := (updateAway b 45 43 _ (by decide)).trans ((updateAway a 44 43 _ (by decide)).trans a43)
    have step4 : BEval R (.set 46 ((reg 40+1)/reg 41-reg 43)) c 1 d := by
      have val : (((reg 40+1)/reg 41-reg 43)).eval c.mem=launch n width := by
        change (c.mem 40+1)/c.mem 41-c.mem 43=_
        rw [c40,c41,c43];rfl
      change BEval R (.set 46 _) c 1 (c.put 46 (launch n width))
      rw [←val]
      obtain ⟨a1,a2⟩:=room c c40 c41
      exact .set ⟨⟨⟨a1,by change 1<R;omega⟩,a2⟩,.inl (by decide),c43.symm ▸ qFit⟩
    have b44 := updateAt a 44 (mature n width)
    refine ⟨d,.seq step1 (.seq step2 (.seq step3 (.seq step4 (.skip _)))),
      (updateAway _ _ _ _ (by decide)).trans c43,
      (updateAway _ _ _ _ (by decide)).trans ((updateAway _ _ _ _ (by decide)).trans b44),
      (updateAway _ _ _ _ (by decide)).trans (updateAt _ _ _),updateAt _ _ _,rfl,rfl,?_⟩
    intro i miss
    simp [regs] at miss
    exact (updateAway _ _ _ _ miss.2.2.2).trans
      ((updateAway _ _ _ _ miss.2.2.1).trans (keepB _ miss.2.1 miss.1))
  · dsimp [program,FixedScaleController.setAll,Cmd.room,Expr.need]
    decide
  · intro n width pos
    refine ⟨?_,?_,?_⟩
    · simp [jobs,mature]
      omega
    · intro j
      simp only [jobs,List.mem_range'_1,mature,born]
      rw [←Nat.le_div_iff_mul_le pos,←Nat.div_lt_iff_lt_mul pos]
      omega
    · have a := Nat.div_add_mod n width
      have b := Nat.div_add_mod (n+1) width
      have m := Nat.mod_lt n pos
      have p := Nat.mod_lt (n+1) pos
      have monotone : n/width ≤ (n+1)/width := Nat.div_le_div_right (by omega)
      have next : (n+1)/width≤n/width+1 := by
        apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul pos).2
        rw [show (n/width+1).succ*width=width*(n/width)+2*width by change (n/width+1+1)*width=_;ring]
        omega
      unfold launch born
      by_cases boundary : (n+1)%width=0
      · simp [boundary]
        have strict : n/width < (n+1)/width := by
          by_contra! h
          have eq : n/width=(n+1)/width := by omega
          rw [eq] at a
          rw [boundary] at b
          omega
        omega
      · simp [boundary]
        have same : n/width=(n+1)/width := by
          by_contra! h
          have eq : (n+1)/width=n/width+1 := by omega
          rw [eq,Nat.mul_add,Nat.mul_one] at b
          omega
        omega
  · intro n level width
    change DelayedDyadic.row n level = _ ∧ _
    have eq : 2*width=2^(level+1) := by dsimp [width];rw [pow_succ,Nat.mul_comm]
    unfold coarse mature born DelayedDyadic.row DelayedDyadic.ready
    rw [eq]
    refine ⟨rfl,?_⟩
    dsimp [width]
    simp only [pow_succ,←Nat.div_div_eq_div_mul]
    omega

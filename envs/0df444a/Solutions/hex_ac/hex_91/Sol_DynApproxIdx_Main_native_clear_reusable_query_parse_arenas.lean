-- Prove2me | solution 1 for DynApproxIdx.Main.native_clear_reusable_query_parse_arenas
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:50:37.066612+00:00
-- url     : https://prove2.me/submissions/8c2797b1-91ed-43ce-97cb-18c85a0cb4f9

import Definitions.hex_f3.hex_df.Def_DynApproxIdx_Main_NativeClearTransientParse

open DynApproxIdx.Main DynApproxIdx.Main.NativeClearTransientParse DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.MeasuredSpliceCompanion (base)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]

private theorem clearRun (R lo hi : ℕ) (s : NatState) (low : 128 ≤ lo) (valid : lo ≤ hi) (fit : hi<R)
    (u38 : s.mem 38=lo) (u39 : s.mem 39=hi) :
    ∃ d,BEval R clear s (3*(hi-lo)+1) d ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀i,lo ≤ i → i < hi → d.mem i=0) ∧ ∀i,i≠38 → (i < lo ∨ hi ≤ i) → d.mem i=s.mem i := by
  have guard : (reg 38).small R s.mem ∧ (reg 39).small R s.mem :=
    ⟨⟨.inl (by decide),by rw [u38];omega⟩,.inl (by decide),u39.symm ▸ fit⟩
  by_cases empty : hi=lo
  · have test : (reg 39).eval s.mem ≤ (reg 38).eval s.mem := by change s.mem 39 ≤ s.mem 38;omega
    refine ⟨s,?_,rfl,rfl,fun _ a b=>False.elim (by omega),fun _ _ _=>rfl⟩
    rw [empty,Nat.sub_self]
    exact .stop guard test
  · let a:=s.put lo 0
    have erase : BEval R (.store (reg 38) 0) s 1 a := by
      change BEval R (.store (reg 38) 0) s 1 (s.put lo 0)
      rw [←show (reg 38).eval s.mem=lo from u38]
      exact .store guard.1 (.inr (by change 128 ≤ s.mem 38;omega)) (by change 0<R;omega)
    let v:=a.put 38 (lo+1)
    have cursor : a.mem 38=lo := (updateAway _ _ _ _ (by omega)).trans u38
    have inc : BEval R (.set 38 (reg 38+1)) a 1 v := by
      change BEval R (.set 38 (reg 38+1)) a 1 (a.put 38 (lo+1))
      have expr : (reg 38+1).eval a.mem=lo+1 := by change a.mem 38+1=lo+1;rw [cursor]
      rw [←expr]
      exact .set ⟨⟨.inl (by decide),by rw [cursor];omega⟩,by change 1<R;omega⟩
    have v38 : v.mem 38=lo+1 := updateAt _ _ _
    have v39 : v.mem 39=hi := (updateAway _ _ _ _ (by decide)).trans ((updateAway _ _ _ _ (by omega)).trans u39)
    obtain ⟨d,work,di,doo,zero,frame⟩:=clearRun R (lo+1) hi v (by omega) (by omega) fit v38 v39
    have test : (reg 38).eval s.mem < (reg 39).eval s.mem := by change s.mem 38 < s.mem 39;omega
    refine ⟨d,?_,di,doo,?_,?_⟩
    · rw [show 3*(hi-lo)+1=1+(1+1)+(3*(hi-(lo+1))+1) by omega]
      exact .more guard test (.seq erase inc) work
    · intro i iLo iHi
      by_cases last : i=lo
      · subst i
        exact (frame _ (by omega) (.inl (by omega))).trans ((updateAway _ _ _ _ (by omega)).trans (updateAt _ _ _))
      · exact zero i (by omega) iHi
    · intro i ne out
      exact (frame _ ne (by omega)).trans ((updateAway _ _ _ _ ne).trans (updateAway _ _ _ _ (by omega)))
termination_by hi-lo
decreasing_by omega

private theorem wipeRun (R lo hi offset stride : ℕ) (expr : Expr) (s : NatState)
    (positive : 1 ≤ stride) (low : 128 ≤ lo) (len : lo ≤ hi) (hFit : hi<R)
    (endFit : offset+hi*stride<R) (span : stride<R) (value : expr.eval s.mem=offset)
    (small : expr.small R s.mem) (preserve : ∀u : NatState,(∀i,i≠38 → u.mem i=s.mem i) →
      expr.eval u.mem=offset ∧ expr.small R u.mem)
    (s40 : s.mem 40=lo) (s41 : s.mem 41=hi) :
    ∃ d,BEval R (wipe expr stride) s (3*(stride*(hi-lo))+3) d ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀i,offset+lo*stride ≤ i → i < offset+hi*stride → d.mem i=0) ∧
      ∀i,i∉regs → (i < offset+lo*stride ∨ offset+hi*stride ≤ i) → d.mem i=s.mem i := by
  let lower:=offset+lo*stride
  let upper:=offset+hi*stride
  let a:=s.put 38 lower
  let b:=a.put 39 upper
  have start : (expr+(reg 40*Expr.lit stride)).eval s.mem=lower := by
    change expr.eval s.mem+s.mem 40*stride=lower
    rw [value,s40]
  have first : BEval R (.set 38 (expr+reg 40*Expr.lit stride)) s 1 a := by
    change BEval R (.set 38 _) s 1 (s.put 38 lower)
    rw [←start]
    exact .set ⟨small,⟨.inl (by decide),s40.symm ▸ (by omega : lo<R)⟩,span⟩
  have keepA (i : ℕ) (ne : i≠38) : a.mem i=s.mem i := updateAway _ _ _ _ ne
  obtain ⟨valueA,smallA⟩:=preserve a keepA
  have finish : (expr+(reg 41*Expr.lit stride)).eval a.mem=upper := by
    change expr.eval a.mem+a.mem 41*stride=upper
    rw [valueA,keepA _ (by decide),s41]
  have last : BEval R (.set 39 (expr+reg 41*Expr.lit stride)) a 1 b := by
    change BEval R (.set 39 _) a 1 (a.put 39 upper)
    rw [←finish]
    exact .set ⟨smallA,⟨.inl (by decide),(keepA _ (by decide)).trans s41 ▸ hFit⟩,span⟩
  have bind : BEval R (args expr stride) s 2 b := .seq first (.seq last (.skip _))
  have b38 : b.mem 38=lower := (updateAway _ _ _ _ (by decide)).trans (updateAt _ _ _)
  have b39 : b.mem 39=upper := updateAt _ _ _
  have floor : 128 ≤ lower := by
    have c := Nat.mul_le_mul_left lo positive
    simp at c
    unfold lower
    omega
  have ordered : lower ≤ upper := Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _
  have delta : upper-lower=stride*(hi-lo) := by
    unfold upper lower
    rw [Nat.add_sub_add_left,Nat.mul_comm hi stride,Nat.mul_comm lo stride,←Nat.mul_sub_left_distrib]
  obtain ⟨d,cleared,di,doo,zero,frame⟩:=clearRun R lower upper b floor ordered endFit b38 b39
  refine ⟨d,?_,di,doo,zero,?_⟩
  · rw [show 3*(stride*(hi-lo))+3=2+(3*(upper-lower)+1) by rw [delta];omega]
    exact .seq bind cleared
  · intro j keys apart
    simp [regs] at keys
    exact (frame j keys.1 apart).trans ((updateAway _ _ _ _ keys.2).trans (keepA j keys.1))

theorem solution : NativeClearTransientParse.Spec := by
  refine ⟨clearRun,?_,?_⟩
  · intro R lo hi C D s ready
    obtain ⟨low,ordered,fit,cFit,dFit,runFit,halfFit,r40,r41,r42,r43⟩:=ready
    have bound : 32<R := by omega
    obtain ⟨u,first,ui,uo,z1,heap1⟩:=wipeRun R lo hi 0 1 0 s (by decide) low ordered fit (by simpa using fit)
      (by omega) rfl (by change 0<R;omega) (fun _ _=>⟨rfl,by change 0<R;omega⟩) r40 r41
    have baseRun : u.mem 42=C := (heap1 _ (by decide) (.inl (by simp;omega))).trans r42
    have baseHalf : u.mem 43=D := (heap1 _ (by decide) (.inl (by simp;omega))).trans r43
    have u40 : u.mem 40=lo := (heap1 _ (by decide) (.inl (by simp;omega))).trans r40
    have u41 : u.mem 41=hi := (heap1 _ (by decide) (.inl (by simp;omega))).trans r41
    have fitRun : C+hi*32<R := by simpa [base,Nat.mul_comm] using runFit
    have fitHalf : D+hi*32<R := by simpa [base,Nat.mul_comm] using halfFit
    obtain ⟨v,second,vi,vo,z2,heap2⟩:=wipeRun R lo hi C 32 (reg 42) u (by decide) low ordered fit
      fitRun bound baseRun ⟨.inl (by decide),baseRun.symm ▸ cFit⟩
      (fun a equal=>by have eq : a.mem 42=C := (equal _ (by decide)).trans baseRun;
                       exact ⟨eq,.inl (by decide),eq.symm ▸ cFit⟩) u40 u41
    have compLow : 128 ≤ C+lo*32 := by have a := Nat.mul_le_mul_left lo (by decide : 1≤32);simp at a;omega
    have v40 : v.mem 40=lo := (heap2 _ (by decide) (.inl (by omega))).trans u40
    have v41 : v.mem 41=hi := (heap2 _ (by decide) (.inl (by omega))).trans u41
    have v43 : v.mem 43=D := (heap2 _ (by decide) (.inl (by omega))).trans baseHalf
    obtain ⟨d,third,di,doo,z3,heap3⟩:=wipeRun R lo hi D 32 (reg 43) v (by decide) low ordered fit fitHalf bound
      v43 ⟨.inl (by decide),v43.symm ▸ dFit⟩
      (fun a same=>by have eq := (same 43 (by decide)).trans v43; exact ⟨eq,.inl (by decide),eq.symm ▸ dFit⟩) v40 v41
    refine ⟨d,?_,di.trans (vi.trans ui),doo.trans (vo.trans uo),?_,?_⟩
    · rw [show 195*(hi-lo)+9=(3*(1*(hi-lo))+3)+((3*(32*(hi-lo))+3)+(3*(32*(hi-lo))+3)) by ring]
      exact .seq first (.seq second third)
    · intro j changed
      unfold InRange base at changed
      simp only [Nat.mul_comm 32] at changed
      have jLo : 128 ≤ j := by
        have h := Nat.mul_le_mul_left lo (by decide : 1≤32);simp at h
        rcases changed with a|a|a <;> omega
      have apart : j∉regs := by simp [regs];omega
      by_cases h3 : D+lo*32≤j ∧ j<D+hi*32
      · exact z3 _ h3.1 h3.2
      · rw [heap3 j apart (by omega)]
        by_cases h2 : C+lo*32≤j ∧ j<C+hi*32
        · exact z2 _ h2.1 h2.2
        · rw [heap2 j apart (by omega)]
          exact z1 _ (by simp;omega) (by simp;omega)
    · intro j regs no
      unfold InRange base at no
      simp only [Nat.mul_comm 32,not_or] at no
      exact (heap3 j regs (by omega)).trans ((heap2 j regs (by omega)).trans (heap1 j regs (by simp;omega)))
  · dsimp [body,wipe,args,FixedScaleController.setAll,clear,step,Cmd.room,Expr.need]
    decide

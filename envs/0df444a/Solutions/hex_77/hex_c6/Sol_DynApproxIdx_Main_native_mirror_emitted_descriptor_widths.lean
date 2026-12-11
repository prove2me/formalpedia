-- Prove2me | solution 1 for DynApproxIdx.Main.native_mirror_emitted_descriptor_widths
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:39:12.665865+00:00
-- url     : https://prove2.me/submissions/72df28c0-c183-4653-91c2-c2e78ca4fe6c

import Definitions.hex_46.hex_65.Def_DynApproxIdx_Main_NativeMirrorDescriptorWidths

open DynApproxIdx.Main DynApproxIdx.Main.NativeMirrorDescriptorWidths DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) : (s.put p value).mem p=value := by simp [NatState.put]

private theorem onReg {R r v : ℕ} {s : NatState} (lo : r < 64) (fit : v < R) (atR : s.mem r=v) :
    (reg r).small R s.mem := ⟨.inl lo,atR.symm ▸ fit⟩

private theorem loadAt {R a c v : ℕ} {s : NatState} (at59 : s.mem 59=a) (floor : 128 ≤ a)
    (room : a+c < R) (atWord : s.mem (a+c)=v) (fit : v<R) :
    (.load (reg 59+Expr.lit c) : Expr).small R s.mem ∧
    (.load (reg 59+Expr.lit c) : Expr).eval s.mem=v := by
  have addr : (reg 59+Expr.lit c).eval s.mem=a+c := by change s.mem 59+c=a+c;rw [at59]
  exact ⟨⟨⟨onReg (by decide) (by omega) at59,by change c<R;omega⟩,by rw [addr];exact .inr (by omega),
    by change s.mem ((reg 59+Expr.lit c).eval s.mem)<R;rw [addr,atWord];exact fit⟩,
    by change s.mem ((reg 59+Expr.lit c).eval s.mem)=v;rw [addr,atWord]⟩

private theorem putReg {R r v : ℕ} {s : NatState} {e : Expr}
    (small : e.small R s.mem) (val : e.eval s.mem=v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←val];exact .set small

theorem solution : NativeMirrorDescriptorWidths.Spec := by
  constructor
  · intro R a wb N rows
    induction rows generalizing a with
    | nil =>
      intro s ok
      obtain ⟨aLo,wLo,aFit,wFit⟩:=ok.region
      obtain ⟨_,at59,at60⟩:=ok.fields
      have guard : (reg 59).small R s.mem ∧ (reg 60).small R s.mem :=
        ⟨onReg (by decide) (by simpa using aFit) at59,onReg (by decide) aFit at60⟩
      have no : (reg 60).eval s.mem ≤ (reg 59).eval s.mem := by change s.mem 60 ≤ s.mem 59;simpa [at59,at60]
      exact ⟨s,.stop guard no,by simpa using at59,by simp,rfl,rfl,fun _ _ _=>rfl⟩
    | cons h rows ih =>
      intro s ok
      obtain ⟨id,width⟩:=h
      obtain ⟨aLo,wLo,aFit,wFit⟩:=ok.region
      obtain ⟨wAt,at59,at60⟩:=ok.fields
      obtain ⟨idFits,widthFits⟩:=ok.widths id width (by simp)
      have inBounds (k : ℕ) (hk : k<6*(rows.length+1)) : a+k < R := by simp at aFit;omega
      have at0 := ok.data 0 (by simp)
      change s.mem (a+5)=id ∧ s.mem (a+4)=width at at0
      have p := loadAt at59 aLo (inBounds 5 (by omega)) at0.1 (by omega : id<R)
      let x:=s.put 55 id
      have x59 : x.mem 59=a := (updateAway _ _ _ _ (by decide)).trans at59
      have xWidth : x.mem (a+4)=width :=
        (updateAway _ _ _ _ (by omega)).trans at0.2
      have q := loadAt x59 aLo (inBounds 4 (by omega)) xWidth widthFits
      let y:=x.put 15 width
      have y14 : y.mem 14=wb :=
        (updateAway _ _ _ _ (by decide)).trans ((updateAway _ _ _ _ (by decide)).trans wAt)
      have y55 : y.mem 55=id :=
        (updateAway _ _ _ _ (by decide)).trans (updateAt _ _ _)
      have y15 : y.mem 15=width := updateAt _ _ _
      have addr : target.eval y.mem=wb+id := by change y.mem 14+y.mem 55=_;rw [y14,y55]
      let z:=y.put (wb+id) width
      have storeExec : BEval R store y 1 z := by
        change BEval _ (.store target (reg 15)) y 1 (y.put (wb+id) width)
        rw [←addr,←y15]
        refine .store ⟨onReg (by decide) (by omega) y14,onReg (by decide) (by omega) y55⟩ ?_
          (onReg (by decide) widthFits y15)
        rw [addr];exact .inr (by omega)
      have z59 : z.mem 59=a := (updateAway _ _ _ _ (by omega)).trans
        ((updateAway _ _ _ _ (by decide)).trans x59)
      let u:=z.put 59 (a+6)
      have incrExec : BEval R (.set 59 (reg 59+6)) z 1 u :=
        putReg ⟨onReg (by decide) (by omega) z59,by change 6<R;omega⟩ (by change z.mem 59+6=a+6;rw [z59])
      have headExec : BEval R step s 4 u :=
        .seq (putReg p.1 p.2) (.seq (putReg q.1 q.2) (.seq storeExec incrExec))
      have keepHead (i : ℕ) (a₁ : i≠15) (a₂ : i≠55) (a₃ : i≠59) (a₄ : i≠wb+id) : u.mem i=s.mem i :=
        (updateAway _ _ _ _ a₃).trans ((updateAway _ _ _ _ a₄).trans
          ((updateAway _ _ _ _ a₁).trans (updateAway _ _ _ _ a₂)))
      have headAt : u.mem (wb+id)=width :=
        (updateAway _ _ _ _ (by omega)).trans (updateAt _ _ _)
      have frameEnd : a+6+6*rows.length=a+6*(rows.length+1) := by omega
      have next : Input R (a+6) wb N rows u := by
        refine ⟨⟨by omega,wLo,by simpa [frameEnd] using aFit,wFit⟩,?_,?_,?_,
          fun i l h=>ok.widths i l (List.mem_cons_of_mem _ h),
          fun i l m p q=>ok.consistent i l m (List.mem_cons_of_mem _ p) (List.mem_cons_of_mem _ q)⟩
        · unfold NativePatchRelay.sep
          have a := ok.apart
          unfold NativePatchRelay.sep at a
          simp only [List.length_cons] at a
          omega
        · refine ⟨(keepHead 14 (by decide) (by decide) (by decide) (by omega)).trans wAt,updateAt _ _ _,?_⟩
          exact (keepHead _ (by decide) (by decide) (by decide) (by omega)).trans (by simpa only [frameEnd,List.length_cons] using at60)
        · intro i hi
          have old := ok.data (i+1) (by simp;omega)
          have a₅ : a+6+6*i+5≠wb+id := by
            have apart := ok.apart
            unfold NativePatchRelay.sep at apart
            simp only [List.length_cons] at apart
            omega
          have a₄ : a+6+6*i+4≠wb+id := by
            have apart := ok.apart
            unfold NativePatchRelay.sep at apart
            simp only [List.length_cons] at apart
            omega
          have addr (j : ℕ) : a+6+6*i+j=a+6*(i+1)+j := by omega
          exact ⟨(keepHead _ (by omega) (by omega) (by omega) a₅).trans (by rw [addr];exact old.1),
            (keepHead _ (by omega) (by omega) (by omega) a₄).trans (by rw [addr];exact old.2)⟩
      obtain ⟨d,tailExec,d59,after,dIn,dOut,keepTail⟩:=ih (a+6) u next
      have yes : (reg 59).eval s.mem < (reg 60).eval s.mem := by change s.mem 59<s.mem 60;simp [at59,at60]
      have fits : (reg 59).small R s.mem ∧ (reg 60).small R s.mem :=
        ⟨onReg (by decide) (by omega) at59,onReg (by decide) aFit at60⟩
      have result : BEval R program s (5*((id,width)::rows).length+1) d := by
        have eval : BEval R program s (1+4+(5*rows.length+1)) d := .more fits yes headExec tailExec
        convert eval using 1 <;> simp <;> omega
      refine ⟨d,result,by simpa only [frameEnd,List.length_cons] using d59,?_,dIn,dOut,?_⟩
      · intro key value here
        rcases List.mem_cons.mp here with eq|later
        · cases eq
          by_cases used : ∃v,(id,v)∈rows
          · obtain ⟨v,hv⟩:=used
            exact (after id v hv).trans (ok.consistent id v width (List.mem_cons_of_mem _ hv) (by simp))
          · apply (keepTail _ (by simp;omega) ?_).trans headAt
            intro key value here eq
            have ids := Nat.add_left_cancel eq
            subst key
            exact used ⟨value,here⟩
        · exact after key value later
      · intro i off apart
        simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at off
        exact (keepTail i (by simp [off.1,off.2.1,off.2.2])
          (fun k v h=>apart k v (List.mem_cons_of_mem _ h))).trans
            (keepHead _ off.1 off.2.1 off.2.2 (apart id width (by simp)))
  · dsimp [program,step,idWord,spanWord,store,target,Cmd.room,Expr.need]
    decide

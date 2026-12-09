-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_terminal_binary_search
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:47:35.010478+00:00
-- url     : https://prove2.me/submissions/f8260163-7ae1-4d36-9896-2323060b7441

import Definitions.hex_44.hex_2b.Def_DynApproxIdx_Main_NativeTerminalBisect
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeTerminalBisect
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
private theorem one {R B size lo d:ℕ} {I:NatState→Prop} {hold:ℕ→Prop} {test:ℕ→Bool} {cmp:Cmd} {s:NatState}
    (stable:Stable I) (saved:∀j,hold j → untouchedRegister j) (oracle:Comparator R B size I hold test cmp) (start:I s)
    (low:s.mem 60=lo) (width:s.mem 61=d+1) (edge:lo+(d+1) ≤ size) (fit:size<R) (big:2<R):
    let half:=(d+1)/2
    let j:=lo+half
    ∃n t,BEval R (NativeTerminalBisect.step cmp) s n t ∧ n ≤ B+5 ∧ I t ∧
      t.mem 60=(if test j then lo else j+1) ∧ t.mem 61=(if test j then half else d-half) ∧
      t.input=s.input ∧ t.output=s.output ∧ ∀q,hold q → t.mem q=s.mem q:=by
  intro half j
  let a:=s.put 63 half
  let u:=a.put 62 j
  have hh:half<d+1:=by dsimp [half];omega
  have jlim:j<size:=by dsimp [j];omega
  have hf:half<R:=by omega
  have jf:j<R:=jlim.trans fit
  have evalHalf:(reg 61/2:Expr).eval s.mem=half:=by change s.mem 61/2=(d+1)/2;rw [width]
  have first:BEval R (.set 63 (reg 61/2)) s 1 a:=by
    change BEval _ _ _ _ (s.put 63 half);rw [←evalHalf];exact .set ⟨⟨Or.inl (by decide),width ▸ (by omega)⟩,big⟩
  have a63:a.mem 63=half:=by simp [a,NatState.put]
  have a60:a.mem 60=lo:=by simpa [a,NatState.put] using low
  have evalJ:(reg 60+reg 63:Expr).eval a.mem=j:=by change a.mem 60+a.mem 63=lo+half;rw [a60,a63]
  have second:BEval R (.set 62 (reg 60+reg 63)) a 1 u:=by
    change BEval _ _ _ _ (a.put 62 j);rw [←evalJ];exact .set ⟨⟨Or.inl (by decide),a60 ▸ (by omega)⟩,Or.inl (by decide),a63 ▸ hf⟩
  have u62:u.mem 62=j:=by simp [u,NatState.put]
  obtain ⟨m,v,call,time,iv,flag,frame,vin,vout,held⟩:=oracle u (stable _ (stable _ start 63 (by decide) (by decide) _) 62 (by decide) (by decide) _) (u62 ▸ jlim)
  rw [u62] at flag
  have v60:v.mem 60=lo:=by simpa [u,a,NatState.put,low] using frame 60 (by decide) (by decide)
  have v61:v.mem 61=d+1:=by simpa [u,a,NatState.put,width] using frame 61 (by decide) (by decide)
  have v62:v.mem 62=j:=(frame 62 (by decide) (by decide)).trans u62
  have v63:v.mem 63=half:=by simpa [u,a,NatState.put] using frame 63 (by decide) (by decide)
  have preserve (q:ℕ) (hq:hold q):v.mem q=s.mem q:=by
    have hg:=saved q hq
    simpa [u,a,NatState.put,Function.update_of_ne hg.2.2.1,Function.update_of_ne hg.2.2.2] using held q hq
  cases eq:test j with
  | true=>
    have yes:v.mem 22=1:=by simpa [eq] using flag
    let t:=v.put 61 half
    have set_:BEval R (.set 61 (reg 63)) v 1 t:=by change BEval _ _ _ _ (v.put 61 half);rw [←v63];exact .set ⟨Or.inl (by decide),v63 ▸ hf⟩
    have branch:BEval R choose v 2 t:=.yes ⟨by change 0<R;omega,⟨Or.inl (by decide),yes ▸ (by omega)⟩⟩ (by change 0<v.mem 22;omega) set_
    refine ⟨_,t,.seq first (.seq second (.seq call (.seq branch (.skip _)))),by omega,stable _ iv 61 (by decide) (by decide) _,?_,?_,vin,vout,?_⟩
    · simpa [t,NatState.put] using v60
    · simp [t,NatState.put]
    · intro q h;simpa [t,NatState.put,Function.update_of_ne (saved q h).2.1] using preserve q h
  | false=>
    have no:v.mem 22=0:=by simpa [eq] using flag
    let w:=v.put 60 (j+1)
    let t:=w.put 61 (d-half)
    have plus:BEval R (.set 60 (reg 62+1)) v 1 w:=by
      change BEval _ _ _ _ (v.put 60 (j+1));rw [←v62];exact .set ⟨⟨Or.inl (by decide),v62 ▸ jf⟩,by change 1<R;omega⟩
    have wd:w.mem 61=d+1:=by simpa [w,NatState.put] using v61
    have wh:w.mem 63=half:=by simpa [w,NatState.put] using v63
    have expr:(reg 61-reg 63-1:Expr).eval w.mem=d-half:=by change w.mem 61-w.mem 63-1=d-half;omega
    have minus:BEval R (.set 61 (reg 61-reg 63-1)) w 1 t:=by
      change BEval _ _ _ _ (w.put 61 (d-half));rw [←expr];exact .set ⟨⟨⟨Or.inl (by decide),wd ▸ (by omega)⟩,Or.inl (by decide),wh ▸ hf⟩,by change 1<R;omega⟩
    have branch:BEval R choose v 3 t:=.no ⟨by change 0<R;omega,⟨Or.inl (by decide),no ▸ (by omega)⟩⟩ (by change v.mem 22 ≤ 0;omega) (.seq plus (.seq minus (.skip _)))
    refine ⟨_,t,.seq first (.seq second (.seq call (.seq branch (.skip _)))),by omega,stable _ (stable _ iv 60 (by decide) (by decide) _) 61 (by decide) (by decide) _,?_,?_,vin,vout,?_⟩
    · simp [t,w,NatState.put]
    · simp [t,NatState.put]
    · intro q h;simpa [t,w,NatState.put,Function.update_of_ne (saved q h).1,Function.update_of_ne (saved q h).2.1] using preserve q h
private theorem seekRun {R B size:ℕ} {I:NatState→Prop} {hold:ℕ→Prop} {test:ℕ→Bool} {cmp:Cmd}
    (stable:Stable I) (saved:∀j,hold j → untouchedRegister j) (oracle:Comparator R B size I hold test cmp) (fit:size<R) (big:2<R)
    (fuel lo width:ℕ) (s:NatState) (start:I s) (a:s.mem 60=lo) (b:s.mem 61=width) (end_:lo+width ≤ size) (enough:width<2^fuel) :
    let ans:=TerminalPrefixSearch.seek fuel lo width test
    ∃ n v,BEval R (NativeTerminalBisect.seek cmp) s n v ∧ n ≤ 1+(B+6)*ans.2.length ∧ ans.2.length ≤ fuel ∧
      I v ∧ v.mem 60=ans.1 ∧ v.mem 61=0 ∧ v.input=s.input ∧ v.output=s.output ∧ ∀j,hold j → v.mem j=s.mem j:=by
  intro ans
  have small:(reg 61).small R s.mem:=⟨Or.inl (by decide),b ▸ (by omega)⟩
  induction fuel generalizing lo width s with
  | zero=>
    have z:width=0:=by simpa using enough
    exact ⟨1,s,.stop ⟨by change 0<R;omega,small⟩ (by change s.mem 61 ≤ 0;omega),by simp [ans,TerminalPrefixSearch.seek],by simp [ans,TerminalPrefixSearch.seek],
      start,a,b.trans z,rfl,rfl,by simp⟩
  | succ f ih=>
    cases width with
    | zero=>exact ⟨1,s,.stop ⟨by change 0<R;omega,small⟩ (by change s.mem 61 ≤ 0;omega),by simp [ans,TerminalPrefixSearch.seek],by simp [ans,TerminalPrefixSearch.seek],start,a,b,rfl,rfl,by simp⟩
    | succ d=>
      let half:=(d+1)/2
      let j:=lo+half
      let l:=if test j then lo else j+1
      let w:=if test j then half else d-half
      have hh:half<d+1:=by dsimp [half];omega
      have ed:l+w ≤ size:=by dsimp only [l,w,j];split <;>omega
      have rem:w<2^f:=by rw [pow_succ] at enough;dsimp only [w,half];split <;>omega
      obtain ⟨k,t,head,kt,it,ta,tb,ti,to_,keep⟩:=one stable saved oracle start a b end_ fit big
      obtain ⟨n,v,tail,nt,sl,iv,va,vb,vi,vo,frame⟩:=ih l w t it ta tb ed rem ⟨Or.inl (by decide),tb ▸ (by omega : w<R)⟩
      have link_:ans=((TerminalPrefixSearch.seek f l w test).1,j::(TerminalPrefixSearch.seek f l w test).2):=by
        dsimp only [ans,TerminalPrefixSearch.seek];by_cases eq:test j <;>simp [l,w,j,half] at eq ⊢ <;>simp [eq]
      rw [link_]
      exact ⟨_,v,.more ⟨by change 0<R;omega,small⟩ (by change 0<s.mem 61;omega) head tail,
        by simp;rw [Nat.mul_add] <;>omega,by simp;omega,iv,va,vb,vi.trans ti,vo.trans to_,fun j h=>(frame j h).trans (keep j h)⟩
theorem solution (σ bound size lo width:ℕ) (I:NatState→Prop) (hold:ℕ→Prop) (test:ℕ→Bool) (cmp:Cmd) (s:NatState)
    (stable:Stable I) (saved:∀j,hold j → untouchedRegister j)
    (oracle:Comparator (cap σ) bound size I hold test cmp) (valid:I s) (room:cmp.room)
    (fit:size<cap σ) (low:s.mem 60=lo) (widthReg:s.mem 61=width) (end_:lo+width ≤ size):
    let ans:=TerminalPrefixSearch.seek (Nat.clog 2 (width+1)) lo width test
    ∃n v,BEval (cap σ) (NativeTerminalBisect.seek cmp) s n v ∧ n ≤ 1+(bound+6)*ans.2.length ∧ ans.2.length ≤ Nat.clog 2 (width+1) ∧
      I v ∧ v.mem 60=ans.1 ∧ v.mem 61=0 ∧ v.input=s.input ∧ v.output=s.output ∧ (∀j,hold j → v.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*((NativeTerminalBisect.seek cmp).degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc ((NativeTerminalBisect.seek cmp).emit.code pc) →
        Matches s (view st) → ∃ j,j ≤ ((NativeTerminalBisect.seek cmp).emit.size+2)*n ∧ (run P ω st j).pc=pc+(NativeTerminalBisect.seek cmp).emit.size ∧
          Matches v (view (run P ω st j)) ∧ (∀i<j,¬IsCompleted P (run P ω st i)) ∧
          ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by
  intro ans
  have large:2<cap σ:=by unfold cap;have le:=Nat.pow_le_pow_left (by omega : 3 ≤ σ+3) 8;omega
  have enough:width<2^Nat.clog 2 (width+1):=by have:=Nat.le_pow_clog (b:=2) (by decide) (width+1);omega
  obtain ⟨n,v,path,time,count,state,dest,zero,inp,out,keep⟩:=seekRun stable saved oracle fit large _ lo width s valid low widthReg end_ enough
  refine ⟨_,v,path,time,count,state,dest,zero,inp,out,keep,?_⟩
  intro w pc st P ω wide entry code start
  have full:(NativeTerminalBisect.seek cmp).room:=by
    repeat' first | exact room | apply And.intro | exact True.intro | decide
  obtain ⟨j,time,pc',state,inside,peak⟩:=native_command_link _ full σ w wide s v _ path P ω pc st entry code start
  exact ⟨j,time,pc',state,fun i hi=>(inside i hi).2.2,peak⟩

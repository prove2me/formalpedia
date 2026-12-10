-- Prove2me | solution 1 for DynApproxIdx.Main.native_select_current_edit_pass
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:34:30.797816+00:00
-- url     : https://prove2.me/submissions/3b4c38a3-d708-4c66-93b3-aa276e849fac

import Definitions.hex_a1.hex_75.Def_DynApproxIdx_Main_NativeSelectEditPass
import Theorems.hex_bf.hex_66.Thm_DynApproxIdx_Main_native_branch_on_two_bounded_words
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair NativeSelectEditPass
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private def Progress {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n slack : ℕ) :=
  (∀j<n,¬IsCompleted P (run P ω s j)) ∧ ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑n+↑slack

private theorem join {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m x y : ℕ)
    (a : Progress P ω s n x) (b : Progress P ω (run P ω s n) m y) :
    Progress P ω s (n+m) (x+y) := by
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases small:j<n
    · exact a.1 _ small
    rw [show j=n+(j-n) by omega,splitTime]
    exact b.1 _ (by omega)
  · intro j hj
    by_cases small:j ≤ n
    · have h1 : (↑n:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast (show n ≤ n+m by omega)
      have h2 : (↑x:ℕ∞) ≤ ↑(x+y) := by exact_mod_cast (show x ≤ x+y by omega)
      exact (a.2 _ small).trans (add_le_add (add_le_add le_rfl h1) h2)
    rw [show j=n+(j-n) by omega,splitTime]
    calc
      _ ≤ usedCells (run P ω s n)+↑m+↑y := b.2 _ (by omega)
      _ ≤ usedCells s+↑n+↑x+↑m+↑y := add_le_add (add_le_add (a.2 _ le_rfl) le_rfl) le_rfl
      _ = _ := by push_cast;abel

private theorem putEq (s : NatState) (r v i : ℕ) (neq : i≠r) : (s.put r v).mem i=s.mem i := by
  simp [NatState.put,Function.update_of_ne neq]

private theorem observed {w : ℕ} (s : Config w) : Matches (TemporarySideJournal.observe s) (view s) := by
  refine ⟨?_,rfl,rfl⟩
  intro i hi;rfl

private theorem progress {w : ℕ} {P : Program} {ω : ℕ→BitVec w} {s : Config w} {n : ℕ}
    (o : ∀j<n,¬IsCompleted P (run P ω s j)) (b : ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑j) :
    Progress P ω s n 0 := ⟨o,fun i hi=>by simpa using (b i hi).trans (add_le_add le_rfl (by exact_mod_cast hi))⟩

private theorem joinCoin {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m : ℕ)
    (a : ∀i ≤ n,(run P ω s i).coinPos=s.coinPos)
    (b : ∀i ≤ m,(run P ω (run P ω s n) i).coinPos=(run P ω s n).coinPos) :
    ∀i ≤ n+m,(run P ω s i).coinPos=s.coinPos := by
  intro i hi
  by_cases first:i ≤ n
  · exact a i first
  rw [show i=n+(i-n) by omega,splitTime]
  exact (b _ (by omega)).trans (a n le_rfl)

private theorem atLit {R i v : ℕ} (s : NatState) (hi:128 ≤ i) (addr:i<R) (hit:s.mem i=v) (fit:v<R) : (loadWord i).small R s.mem :=
  ⟨addr,.inr hi,hit.trans_lt fit⟩

private theorem guardPart (σ w pc yes no j H : ℕ) (P : Program) (ω : ℕ→BitVec w) (c : Config w)
    (room:142<cap σ) (jf:j<cap σ) (hf:H<cap σ) (js:2*j<2^w) (hs:2*H<2^w)
    (jv:(c.mem passCell).toNat=j) (hv:(c.mem (header+5)).toNat=H)
    (wide:8*(loadCursor.degree+1)*Nat.clog 2 (σ+3) ≤ w)
    (addr:At P pc (loadCursor.emit.code pc ++ NativeBranchBoundedUnsigned.code 54 23 58 yes no)) (entry:c.pc=pc) :
  ∃ n,n ≤ (loadCursor.emit.size+2)*2+3 ∧ let d:=run P ω c n
    d.pc=NativeBranchBoundedUnsigned.target j H yes no ∧ (∀i,128 ≤ i → d.mem i=c.mem i) ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i<n,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ n,(run P ω c i).coinPos=c.coinPos ∧ usedCells (run P ω c i) ≤ usedCells c+↑n := by
  let s:=TemporarySideJournal.observe c
  let u:=s.put 23 j
  let v:=u.put 58 H
  have jv' : s.mem passCell=j := jv
  have hv' : u.mem (header+5)=H := (putEq _ _ _ _ (by decide)).trans hv
  have a : BEval (cap σ) (.set 23 (loadWord passCell)) s 1 u := by
    change BEval _ _ _ _ (s.put 23 j)
    have value : (loadWord passCell).eval s.mem=j := jv'
    rw [←value];exact .set (atLit s (by decide) room jv' jf)
  have b : BEval (cap σ) (.set 58 (loadWord (header+5))) u 1 v := by
    change BEval _ _ _ _ (u.put 58 H)
    have value : (loadWord (header+5)).eval u.mem=H := hv'
    rw [←value];exact .set (atLit u (by decide) (by change 133 < cap σ;omega) hv' hf)
  have e : BEval (cap σ) loadCursor s 2 v := .seq a b
  have hr : loadCursor.room := by dsimp [loadCursor,Cmd.room,Expr.need,loadWord,passCell,header];decide
  obtain ⟨k,kt,point,link,inside,peaks⟩:=native_command_link _ hr σ w wide s v 2 e P ω pc c entry (leftAt addr) (observed c)
  let q:=run P ω c k
  have atBranch:=afterAt (A:=loadCursor.emit.code pc) (B:=NativeBranchBoundedUnsigned.code 54 23 58 yes no) addr
  rw [blen] at atBranch
  have q23 : (q.mem 23).toNat=j := (link.mem 23 (.inl (by decide))).trans (by simp [v,u,NatState.put])
  have q58 : (q.mem 58).toNat=H := (link.mem 58 (.inl (by decide))).trans (by simp [v,NatState.put])
  obtain ⟨pc',frame,di,doo,alive,peak⟩:=native_branch_on_two_bounded_words w (guardAt pc) 54 23 58 j H yes no P ω q atBranch point q23 q58 js hs
  let n:=NativeBranchBoundedUnsigned.ticks j H
  have nn : 1 ≤ n ∧ n ≤ 3 := by unfold n NativeBranchBoundedUnsigned.ticks;split <;> omega
  have p1 := progress (fun i hi=>(inside i hi).2.2) (fun i hi=>(peaks i hi).2)
  have p2 : Progress P ω q n 0 := ⟨alive,fun i hi=>by simpa using (peak i hi).2.trans (add_le_add le_rfl (by exact_mod_cast nn.1))⟩
  have prog:=join P ω c k n 0 0 p1 p2
  have coins:=joinCoin P ω c k n (fun i hi=>(peaks i hi).1) (fun i hi=>(peak i hi).1)
  refine ⟨k+n,by omega,?_⟩
  dsimp only
  rw [splitTime P ω c k n]
  refine ⟨pc',?_,di.trans link.input,doo.trans link.output,prog.1,fun i hi=>⟨coins i hi,by simpa using prog.2 i hi⟩⟩
  intro i big
  exact (frame i (by omega)).trans (BitVec.eq_of_toNat_eq
    ((link.mem i (.inr big)).trans ((putEq _ _ _ _ (by omega)).trans (putEq _ _ _ _ (by omega)))))

private theorem tagPart (σ w pc half runs D j t : ℕ) (P : Program) (ω : ℕ→BitVec w) (c : Config w)
    (w0:2<w) (Lo:160 ≤ D) (loc:D+5*j+2<cap σ) (value:t≤1) (db:(c.mem (header+4)).toNat=D)
    (jb:(c.mem passCell).toNat=j) (mb:(c.mem (D+5*j+2)).toNat=t)
    (wide:8*(loadMode.degree+1)*Nat.clog 2 (σ+3) ≤ w) (addr:At P pc (loadMode.emit.code pc ++ NativeBranchBoundedUnsigned.code 54 56 55 half runs))
    (entry:c.pc=pc) :
  ∃ n,n ≤ (loadMode.emit.size+2)*2+3 ∧ let d:=run P ω c n
    d.pc=NativeBranchBoundedUnsigned.target 0 t half runs ∧ (∀i,128 ≤ i → d.mem i=c.mem i) ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i<n,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ n,(run P ω c i).coinPos=c.coinPos ∧ usedCells (run P ω c i) ≤ usedCells c+↑n := by
  let s:=TemporarySideJournal.observe c
  let u:=s.put 55 t
  let v:=u.put 56 0
  have ea : (slotExpr+2 : Expr).eval s.mem=D+5*j+2 := by change (c.mem (header+4)).toNat+5*(c.mem passCell).toNat+2=_;rw [db,jb]
  have hit : tagExpr.eval s.mem=t := by change s.mem ((slotExpr+2 : Expr).eval s.mem)=t;rw [ea];exact mb
  have sm : tagExpr.small (cap σ) s.mem :=
    ⟨⟨⟨atLit s (by decide) (by change 132<cap σ;omega) db (by omega),
      ⟨by change 5<cap σ;omega,atLit s (by decide) (by change 142<cap σ;omega) jb (by omega)⟩⟩,
      by change 2<cap σ;omega⟩,Or.inr (by rw [ea];omega),hit.trans_lt (by omega)⟩
  have a : BEval (cap σ) (.set 55 tagExpr) s 1 u := by
    change BEval _ _ _ _ (s.put 55 t)
    rw [←hit];exact .set sm
  have b : BEval (cap σ) (.set 56 (.lit 0)) u 1 v := .set (by change 0<cap σ;omega)
  have e : BEval (cap σ) loadMode s 2 v := .seq a b
  have hr : loadMode.room := by dsimp [loadMode,tagExpr,slotExpr,Cmd.room,Expr.need,loadWord,passCell,header];decide
  obtain ⟨k,kt,point,link,inside,peaks⟩:=native_command_link _ hr σ w wide s v 2 e P ω pc c entry (leftAt addr) (observed c)
  let q:=run P ω c k
  have atBranch:=afterAt (A:=loadMode.emit.code pc) (B:=NativeBranchBoundedUnsigned.code 54 56 55 half runs) addr
  rw [blen] at atBranch
  have q55 : (q.mem 55).toNat=t := (link.mem 55 (.inl (by decide))).trans (by simp [v,u,NatState.put])
  have q56 : (q.mem 56).toNat=0 := (link.mem 56 (.inl (by decide))).trans (by simp [v,NatState.put])
  have wp : 8 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤w)
  obtain ⟨pc',frame,di,doo,alive,peak⟩:=native_branch_on_two_bounded_words w (pc+loadMode.emit.size) 54 56 55 0 t half runs P ω q atBranch point q56 q55 (by omega) (by omega)
  let n:=NativeBranchBoundedUnsigned.ticks 0 t
  have nn : 1 ≤ n ∧ n ≤ 3 := by unfold n NativeBranchBoundedUnsigned.ticks;split <;> omega
  have p1 := progress (fun i hi=>(inside i hi).2.2) (fun i hi=>(peaks i hi).2)
  have p2 : Progress P ω q n 0 := ⟨alive,fun i hi=>by simpa using (peak i hi).2.trans (add_le_add le_rfl (by exact_mod_cast nn.1))⟩
  have prog:=join P ω c k n 0 0 p1 p2
  have coins:=joinCoin P ω c k n (fun i hi=>(peaks i hi).1) (fun i hi=>(peak i hi).1)
  refine ⟨k+n,by omega,?_⟩
  dsimp only
  rw [splitTime P ω c k n]
  refine ⟨pc',?_,di.trans link.input,doo.trans link.output,prog.1,fun i hi=>⟨coins i hi,by simpa using prog.2 i hi⟩⟩
  intro i big
  exact (frame i (by omega)).trans (BitVec.eq_of_toNat_eq
    ((link.mem i (.inr big)).trans ((putEq _ _ _ _ (by omega)).trans (putEq _ _ _ _ (by omega)))))

theorem solution : NativeSelectEditPass.Spec := by
  intro σ w pc half runs exit D j H r P ω c w0 dLo dHi jFit hFit jCap hCap dir lim idx read wide0 wide1 here entry
  let g:=NativeBranchBoundedUnsigned.code 54 23 58 (modeAt pc) exit
  let m:=loadMode.emit.code (modeAt pc) ++ NativeBranchBoundedUnsigned.code 54 56 55 half runs
  have a : At P pc ((loadCursor.emit.code pc ++ g) ++ m) := by simpa only [NativeSelectEditPass.code,g,m,List.append_assoc] using here
  obtain ⟨n,nt,point,frame,ui,uo,alive,peak⟩:=guardPart σ w pc (modeAt pc) exit j H P ω c
    (by omega) jCap hCap jFit hFit idx lim wide0 (leftAt a) entry
  let u:=run P ω c n
  by_cases live:j<H
  · have rest:=afterAt (A:=loadCursor.emit.code pc ++ g) (B:=m) a
    rw [List.length_append,blen] at rest
    change At P (modeAt pc) m at rest
    have ud : (u.mem (header+4)).toNat=D := (congrArg BitVec.toNat (frame _ (by decide))).trans dir
    have uj : (u.mem passCell).toNat=j := (congrArg BitVec.toNat (frame _ (by decide))).trans idx
    let t:=if r.half then 1 else 0
    have rtag : (c.mem (D+5*j+2)).toNat=t := read live ⟨2,by decide⟩
    have ut : (u.mem (D+5*j+2)).toNat=t := (congrArg BitVec.toNat (frame _ (by omega))).trans rtag
    have tfit : t≤1 := by unfold t;split <;> omega
    obtain ⟨k,kt,found,keep,di,doo,open2,peak2⟩:=tagPart σ w (modeAt pc) half runs D j t P ω u w0 dLo (by omega) tfit ud uj ut wide1 rest
      (point.trans (if_pos live))
    have found' : (run P ω u k).pc=destination j H half runs exit r := by
      refine found.trans ?_
      cases mh:r.half <;> simp [destination,NativeBranchBoundedUnsigned.target,live,t,mh]
    have full := join P ω c n k 0 0 ⟨alive,fun i hi=>by simpa using (peak i hi).2⟩ ⟨open2,fun i hi=>by simpa using (peak2 i hi).2⟩
    have coin := joinCoin P ω c n k (fun i hi=>(peak i hi).1) (fun i hi=>(peak2 i hi).1)
    refine ⟨n+k,by unfold budget;omega,?_⟩
    dsimp only
    rw [splitTime P ω c n k]
    exact ⟨found',fun i hi=>(keep i hi).trans (frame i hi),di.trans ui,doo.trans uo,full.1,fun i hi=>⟨coin i hi,by simpa using full.2 i hi⟩⟩
  · exact ⟨n,by unfold budget;omega,by simpa [NativeBranchBoundedUnsigned.target,destination,live] using point,frame,ui,uo,alive,peak⟩

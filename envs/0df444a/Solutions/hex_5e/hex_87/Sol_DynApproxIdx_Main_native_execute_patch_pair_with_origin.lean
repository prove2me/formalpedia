-- Prove2me | solution 1 for DynApproxIdx.Main.native_execute_patch_pair_with_origin
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T12:34:23.614865+00:00
-- url     : https://prove2.me/submissions/b439a131-d3bb-42da-95a2-c894221f3e80

import Definitions.hex_0e.hex_5a.Def_DynApproxIdx_Main_NativeExecutePatchPairOrigin
import Theorems.hex_f6.hex_df.Thm_DynApproxIdx_Main_native_execute_patch_window_with_origin
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
open DynBrooks DynApproxIdx.Main RangeTree.RAM SignatureArena NativePatchWindowLoad NativeRunBoundaries NativeInternedParsePass
open NativeNumericFormation NativeNumericBatch NativePatchEmission NumericParsePass OrderedNameTable NativeExecutePatchPair
open NativePatchWindowCommit (topField rootField)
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

private theorem windowLength (pc : ℕ) (x : Window) (mode : Pass) :
    pc+(NativeExecutePatchWindow.code pc x mode).length=NativeExecutePatchWindow.endAt pc x mode := by
  simp only [NativeExecutePatchWindow.code,NativeExecutePatchWindow.endAt,NativeExecutePatchWindow.commitAt,
    NativeExecutePatchWindow.emissionAt,List.length_append,blen]
  omega

private theorem namedLen (w : ℕ→ℕ) (t : Table) (rs : List Item) : (named w t rs).length=6*rs.length := by
  induction rs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    let p:=NumericParsePass.put t x
    change (filled w x p.1++named w p.2 xs).length=6*(xs.length+1)
    have len : (filled w x p.1).length=6 := by cases x with | keep=>rfl | make k=>cases k <;>rfl
    rw [List.length_append,len,ih];omega

private theorem windowProof {bits : ℕ} (σ B top root pc : ℕ) (which : Window) (e : Edges) (x : WindowData)
    (w : ℕ→ℕ) (side : ℕ→Bool) (t : Table) (L : List ParseSymbol) (P : Program) (ω : ℕ→BitVec bits) (c : Config bits)
    (arg : Ready σ B top root which e x w side t L c) (wide : WordWidth σ bits e)
    (here : At P pc (NativeExecutePatchWindow.code pc which e.mode)) (entry : c.pc=pc) :
    ∃ (cost words start root' : ℕ) (L' : List ParseSymbol) (z : NatState),
      cost ≤ NativeExecutePatchWindow.budget which e.mode (count t+x.size e) (x.size e) ∧
      let d:=run P ω c cost
      d.pc=NativeExecutePatchWindow.endAt pc which e.mode ∧ Published σ B top words start root' e x which w side t L L' z d ∧
      (∀ j∈SignatureProvenance.optional z 50 (pack t (x.rows e side)).2,j<top → j∈SignatureProvenance.optional ((SignatureArena.observe c).put 50 root) 50 t) ∧
      d.input=c.input ∧ d.output=c.output ∧ (∀i,Outside 64 i → i∉NativePatchWindowLoad.changed → i∉registers →
        (i < top ∨ top+words ≤ i) → (i < start ∨ x.limit ≤ i) →
        i≠topField → i≠rootField → i≠startField which → i≠startField which+1 → d.mem i=c.mem i) ∧
      (∀i < cost,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ cost,(run P ω c i).coinPos=c.coinPos ∧ usedCells (run P ω c i) ≤ usedCells c+↑cost := by
  obtain ⟨floor,topLow,ok,model,names,l,r,ww,ss⟩:=arg
  obtain ⟨cost,words,start,root',L',z,ct,wt,pre,model',spell,len,measure,rowsCap,startCap,span,finish,top',rt,as_,count',rz,placed,org,rows,link,di,doo,frame,alive,peak⟩:=
    native_execute_patch_window_with_origin σ bits B top x.limit x.middle x.source root pc which w side e.mode e.lower e.upper x.ids t L x.text e.left e.right e.side P ω c
      ok model names l r ww ss (wide.1 which) wide.2.1 (wide.2.2 which) entry here
  have atRows : wordsAt (SignatureArena.observe (run P ω c cost)).mem start (named w t (x.rows e side)) := by
    change x.source+3*(x.size e) ≤ start at startCap
    have hi : startField which+1 ≤ 154 := by cases which <;> decide
    have w0 : topField=136 := rfl
    have w1 : rootField=137 := rfl
    intro j valid
    exact (link _ (.inr (by omega)) (by omega) (by omega) (by omega) (by omega)).trans (rows _ valid)
  exact ⟨cost,words,start,root',L',z,ct,finish,⟨wt,pre,model',spell,len,measure,rowsCap,startCap,span,rz,placed,top',rt,as_,count',atRows,link⟩,org,di,doo,frame,alive,peak⟩

private theorem putNe (s : NatState) (v i : ℕ) (h : i≠50) : (s.put 50 v).mem i=s.mem i := by
  simp [NatState.put,Function.update_of_ne h]

theorem solution : NativeExecutePatchPairOrigin.Spec := by
  intro σ bits B top root pc e x y w side t L P ω c first second low wide here entry
  obtain ⟨n,wo,so,ro,L',gOld,nt,point,old,orgOld,ui,uo,frameOld,op1,pk1⟩:=windowProof σ B top root pc .old e x w side t L P ω c first wide (leftAt here) entry
  let u:=run P ω c n
  let t':=(pack t (x.rows e side)).2
  obtain ⟨next,heap,separate⟩:=second wo so ro L' gOld u old frameOld orgOld
  have atNew := afterAt (A:=NativeExecutePatchWindow.code pc .old e.mode) (B:=NativeExecutePatchWindow.code (newAt pc e.mode) .new e.mode) here
  rw [windowLength] at atNew
  obtain ⟨m,wn,sn,rn,L'',gNew,mt,finish,new,orgNew,di,doo,frame,op2,pk2⟩:=windowProof σ B (top+wo) ro (newAt pc e.mode) .new e y w side t' L' P ω u next wide atNew point
  let d:=run P ω u m
  have emitOld:=old
  have emitNew:=new
  obtain ⟨wt,_,_,_,_,_,_,replace,_,_,_,_,_,_,_,_,_⟩:=new
  change top+wo+wordCharge (count t'+y.size e)*(y.size e) ≤ so at heap
  have written : top+wo+wn ≤ so := by omega
  have bof : 157 < top+wo := next.2.1
  have newLow : 157 < sn := by have lo:=next.1;omega
  have oldLow : 157 < so := by have lo:=first.1;have h:=old.2.2.2.2.2.2.2.1;omega
  have fresh (i : ℕ) (lo:128 ≤ i) (hp:i < top+wo ∨ top+wo+wn ≤ i) (h:i < sn ∨ y.limit ≤ i)
      (p:i≠topField) (q:i≠rootField) (l:i≠startField .new) (r:i≠startField .new+1) : d.mem i=u.mem i := by
    have a : ∀j∈NativePatchWindowLoad.changed,j<64 := by decide
    have b : ∀j∈registers,j<64 := by decide
    exact frame i (.inr lo) (fun inc=>by have hi:=a i inc;omega) (fun inc=>by have hi:=b i inc;omega) hp h p q l r
  obtain ⟨_,_,_,_,_,_,_,_,lengthOld,_,_,_,_,oldStart,oldCount,oldRows,_⟩:=old
  have as_ : (d.mem (startField .old)).toNat=so :=
    (congrArg BitVec.toNat (fresh _ (by decide) (.inl (by change 151 < top+wo;omega)) (.inl (by change 151 < sn;omega))
      (by decide) (by decide) (by decide) (by decide))).trans oldStart
  have ac : (d.mem (startField .old+1)).toNat=(x.rows e side).length :=
    (congrArg BitVec.toNat (fresh _ (by decide) (.inl (by change 152 < top+wo;omega)) (.inl (by change 152 < sn;omega))
      (by decide) (by decide) (by decide) (by decide))).trans oldCount
  have ab : wordsAt (SignatureArena.observe d).mem so (named w t (x.rows e side)) := by
    intro i hi
    rw [namedLen] at hi
    have outside : so+i < sn ∨ y.limit ≤ so+i := separate.imp (fun h=>by omega) (fun h=>by omega)
    exact (congrArg BitVec.toNat (fresh _ (by omega) (.inr (by omega)) outside
      (by change so+i≠136;omega) (by change so+i≠137;omega) (by change so+i≠153;omega) (by change so+i≠154;omega))).trans (oldRows i (by rwa [namedLen]))
  let t'':=(pack t' (y.rows e side)).2
  have tr:=native_transport_signature_reachable_records
  have topLo : 157 < top := first.2.1
  have e1:=emitOld
  have e2:=emitNew
  obtain ⟨_,_,_,_,_,_,_,_,_,rzO,plO,_,_,_,_,_,linkO⟩:=e1
  obtain ⟨_,_,_,_,_,_,_,_,_,rzN,plN,_,_,_,_,_,linkN⟩:=e2
  have nodesOld : ∀ p∈SignatureProvenance.optional gOld 50 t',158 ≤ p := by
    intro p hp
    by_cases h : p<top
    · have := low p (orgOld p hp h);omega
    · omega
  have transOld:=tr.2.2 B (cap σ) (top+wo) B (top+wo) 50 50 gOld ((SignatureArena.observe u).put 50 ro) t' plO le_rfl le_rfl
    (by simp [NatState.put];exact rzO.symm)
    (by
      intro p hp j hj
      have := nodesOld p hp
      rw [putNe _ _ _ (by omega)]
      exact linkO (p+j) (.inr (by omega)) (by change p+j≠136;omega) (by change p+j≠137;omega) (by change p+j≠151;omega) (by change p+j≠152;omega))
  have nodesNew : ∀ p∈SignatureProvenance.optional gNew 50 t'',158 ≤ p := by
    intro p hp
    by_cases h : p<top+wo
    · have h1 := orgNew p hp h
      rw [transOld.2] at h1
      exact nodesOld p h1
    · omega
  have transNew:=tr.2.2 B (cap σ) (top+wo+wn) B (top+wo+wn) 50 50 gNew ((SignatureArena.observe d).put 50 rn) t'' plN le_rfl le_rfl
    (by simp [NatState.put];exact rzN.symm)
    (by
      intro p hp j hj
      have := nodesNew p hp
      rw [putNe _ _ _ (by omega)]
      exact linkN (p+j) (.inr (by omega)) (by change p+j≠136;omega) (by change p+j≠137;omega) (by change p+j≠153;omega) (by change p+j≠154;omega))
  have originAll : ∀ j∈SignatureProvenance.optional ((SignatureArena.observe d).put 50 rn) 50 t'',j<top →
      j∈SignatureProvenance.optional ((SignatureArena.observe c).put 50 root) 50 t := by
    intro p hp hlt
    rw [transNew.2] at hp
    have h1 := orgNew p hp (by omega)
    rw [transOld.2] at h1
    exact orgOld p h1 hlt
  have nodesAll : ∀ j∈SignatureProvenance.optional ((SignatureArena.observe d).put 50 rn) 50 t'',158 ≤ j := by
    intro p hp;rw [transNew.2] at hp;exact nodesNew p hp
  have abTime : n+m ≤ NativeExecutePatchWindow.budget .old e.mode (count t+x.size e) (x.size e)+
      NativeExecutePatchWindow.budget .new e.mode (count t'+y.size e) (y.size e) := Nat.add_le_add nt mt
  have prog1 : Progress P ω c n 0 := ⟨op1,fun j hi=>by simpa using (pk1 j hi).2⟩
  have prog2 : Progress P ω u m 0 := ⟨op2,fun j hi=>by simpa using (pk2 j hi).2⟩
  have prog:=join P ω c n m 0 0 prog1 prog2
  have coins:=joinCoin P ω c n m (fun j hi=>(pk1 j hi).1) (fun j hi=>(pk2 j hi).1)
  refine ⟨n+m,wo,wn,so,sn,ro,rn,L',L'',gOld,gNew,u,abTime,?_⟩
  dsimp only
  rw [splitTime P ω c n m]
  refine ⟨finish,emitOld,emitNew,transNew.1,originAll,nodesAll,as_,ac,ab,di.trans ui,doo.trans uo,?_,prog.1,fun i hi=>⟨coins i hi,by simpa using prog.2 i hi⟩⟩
  intro i low hp po pn hTop hRoot p0 p1 n0 n1
  have oldHp : i < top ∨ top+wo ≤ i := hp.imp id (fun h=>by omega)
  have newHp : i < top+wo ∨ top+wo+wn ≤ i := hp.imp (fun h=>by omega) id
  have a : ∀j∈NativePatchWindowLoad.changed,j<64 := by decide
  have b : ∀j∈registers,j<64 := by decide
  have orig := frameOld i (.inr low) (fun inc=>by have hi:=a i inc;omega) (fun inc=>by have hi:=b i inc;omega) oldHp po hTop hRoot p0 p1
  exact (fresh i low newHp pn hTop hRoot n0 n1).trans orig

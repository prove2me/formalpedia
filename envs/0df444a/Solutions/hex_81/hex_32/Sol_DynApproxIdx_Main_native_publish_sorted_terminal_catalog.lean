-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_sorted_terminal_catalog
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:42:43.943621+00:00
-- url     : https://prove2.me/submissions/3fa33727-3758-44e0-af7a-54b62c7fcfc8

import Definitions.hex_52.hex_84.Def_DynApproxIdx_Main_NativePublishTerminalCatalog
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeNumericFormation NativePublishTerminalCatalog NativeLexCatalogOrder
open AnchorTerminalPostings AnchorCartesianRows RangeTableArenas
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 4200000

private theorem keep (s : NatState) (p v j : ℕ) (h : j≠p) : (s.put p v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne h]
private theorem atReg {R r v : ℕ} (s : NatState) (lo : r < 64) (fit : v < R) (eq : s.mem r=v) : (reg r).small R s.mem :=
  ⟨.inl lo,eq.trans_lt fit⟩
private theorem setVal {R r v : ℕ} {e : Expr} (s : NatState) (h : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by rw [←eq];exact .set h
private theorem storeVal {R p v : ℕ} {a e : Expr} (s : NatState) (lo : 128  ≤  p) (ad : a.eval s.mem=p) (val : e.eval s.mem=v)
    (sa : a.small R s.mem) (se : e.small R s.mem) : BEval R (.store a e) s 1 (s.put p v) := by
  have h : Outside 64 (a.eval s.mem) := by rw [ad];exact .inr lo
  rw [←ad,←val];exact .store sa h se
private theorem readVal {R p v : ℕ} {e : Expr} (s : NatState) (sm : e.small R s.mem) (ep : e.eval s.mem=p) (hp : 128  ≤  p)
    (h : s.mem p=v) (vr : v < R) : (Expr.load e).small R s.mem ∧ (Expr.load e).eval s.mem=v := by
  refine ⟨⟨sm,?_,?_⟩,?_⟩
  · rw [ep];exact .inr hp
  · rwa [ep,h]
  · change s.mem (e.eval s.mem)=v;rw [ep,h]

private theorem recordFields (back : Bool) (x : Entry) (s : NatState) (h : wordsAt s.mem x.key.descriptor (x.descriptor back)) :
    s.mem (x.key.descriptor+0)=x.key.vector ∧ s.mem (x.key.descriptor+1)=x.key.slices.length ∧ s.mem (x.key.descriptor+3)=x.owner :=
  ⟨h 0 (by change 0 < 4;decide),h 1 (by change 1 < 4;decide),h 3 (by change 3 < 4;decide)⟩

private theorem protectedNot (b bank dest n j i : ℕ) (h : untouched b bank dest n j) (valid : i < n) :
    j≠dest+2*i ∧ j≠dest+2*i+1 ∧ j≠axis b bank i := ⟨by have z:=h.1;omega,by have z:=h.1;omega,h.2 _ valid⟩

private theorem emitEntry (back : Bool) (R b bank input dest : ℕ) (xs : List Entry) (s : NatState) (h : Input back R b bank input dest xs s)
    (i : ℕ) (hi : i < xs.length) (cursor : s.mem 42=i) :
    ∃ d,BEval R one s 5 d ∧ d.mem (dest+2*i)=xs[i].key.vector ∧ d.mem (dest+2*i+1)=xs[i].key.slices.length ∧
      d.mem (axis b bank i)=xs[i].owner ∧ d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠41 → j≠43 →
        j≠dest+2*i → j≠dest+2*i+1 → j≠axis b bank i → d.mem j=s.mem j := by
  let e:=xs[i]
  let p:=dest+2*i
  let posting:=axis b bank i
  let u:=s.put 41 e.key.descriptor
  let v:=u.put 43 p
  let a:=v.put p e.key.vector
  let c:=a.put (p+1) e.key.slices.length
  let d:=c.put posting e.owner
  obtain ⟨bFit,bankFit,⟨inputLo,inputFit⟩,⟨destLo,destFit⟩,s59,s37,s38,s39,s40,ptrs,records,rFrame,dFrame,separate⟩:=h
  have iR : i < R := by omega
  have pR : p+1 < R := by dsimp [p];omega
  have pLo : 128 ≤ p := by dsimp [p];omega
  have ref : s.mem (input+i)=e.key.descriptor := by
    have bound : i < (references xs).length := by simpa [references] using hi
    have eq:=ptrs i bound
    rw [getElem!_pos (references xs) i bound] at eq
    simpa [references,e] using eq
  obtain ⟨eLo,eR,assembly,fields⟩:=records e (List.getElem_mem hi)
  obtain ⟨field0,field1,field3⟩:=recordFields back e s assembly
  have e0 : e.key.vector < R := fields _ (by simp [Entry.descriptor,Key.words])
  have e1 : e.key.slices.length < R := fields _ (by simp [Entry.descriptor,Key.words])
  have e3 : e.owner < R := fields _ (by simp [Entry.descriptor])
  have trueFields (j : ℕ) (hj : j < 4) := protectedNot b bank dest xs.length (e.key.descriptor+j) i (dFrame e (List.getElem_mem hi) j hj) hi
  have read := readVal (R:=R) (e:=NativePublishTerminalCatalog.index) s ⟨atReg s (by decide) (by omega) s38,atReg s (by decide) iR cursor⟩
    (show index.eval s.mem=input+i by change s.mem 38+s.mem 42=input+i;rw [s38,cursor]) (by omega) ref (by omega)
  have t0 : BEval R (.set 41 (.load index)) s 1 u := setVal s read.1 read.2
  have u40 : u.mem 40=dest := s40
  have u42 : u.mem 42=i := cursor
  have t1 : BEval R (.set 43 rowPtr) u 1 v := setVal u ⟨atReg u (by decide) (by omega) u40,⟨by change 2 < R;omega,atReg u (by decide) iR u42⟩⟩
    (by change u.mem 40+2*u.mem 42=p;rw [u40,u42])
  have v43 : v.mem 43=p := by simp [v,NatState.put]
  have v41 : v.mem 41=e.key.descriptor := by simp [v,u,NatState.put]
  have a43 : a.mem 43=p := (keep _ _ _ _ (by omega)).trans v43
  have above (j : ℕ) (h : 128 ≤ j) : v.mem j=s.mem j := (keep _ _ _ _ (by omega)).trans (keep _ _ _ _ (by omega))
  have loadField (u : NatState) (j value : ℕ) (hj : j < 4) (vu : u.mem 41=e.key.descriptor)
      (actual : u.mem (e.key.descriptor+j)=value) (valFit : value < R) : (getField j).small R u.mem ∧ (getField j).eval u.mem=value :=
    readVal u ⟨atReg u (by decide) (by omega) vu,by change j < R;omega⟩
      (by change u.mem 41+j=e.key.descriptor+j;rw [vu]) (by omega) actual valFit
  have col0 := loadField v 0 e.key.vector (by decide) v41 ((above _ (by omega)).trans field0) e0
  have t2 : BEval R (.store (reg 43) (getField 0)) v 1 a := storeVal v pLo v43 col0.2 (atReg v (by decide) (by omega) v43) col0.1
  have a41 : a.mem 41=e.key.descriptor := (keep _ _ _ _ (by omega)).trans v41
  have aWord : a.mem (e.key.descriptor+1)=e.key.slices.length := (keep _ _ _ _ (trueFields 1 (by decide)).1).trans ((above _ (by omega)).trans field1)
  have col1 := loadField a 1 e.key.slices.length (by decide) a41 aWord e1
  have t3 : BEval R (.store (reg 43+1) (getField 1)) a 1 c := storeVal a (by omega)
    (by change a.mem 43+1=p+1;rw [a43]) col1.2 ⟨atReg a (by decide) (by omega) a43,by change 1 < R;omega⟩ col1.1
  have c41 : c.mem 41=e.key.descriptor := (keep _ _ _ _ (by omega)).trans a41
  have cWord : c.mem (e.key.descriptor+3)=e.owner := (keep _ _ _ _ (trueFields 3 (by decide)).2.1).trans
    ((keep _ _ _ _ (trueFields 3 (by decide)).1).trans ((above _ (by omega)).trans field3))
  have col3 := loadField c 3 e.owner (by decide) c41 cWord e3
  have cLo (j : ℕ) (hi : j < 64) (a0 : j≠41) (a1 : j≠43) : c.mem j=s.mem j :=
    (keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ a1).trans (keep _ _ _ _ a0)))
  have c59 : c.mem 59=b := (cLo _ (by decide) (by decide) (by decide)).trans s59
  have c37 : c.mem 37=bank := (cLo _ (by decide) (by decide) (by decide)).trans s37
  have c42 : c.mem 42=i := (cLo _ (by decide) (by decide) (by decide)).trans cursor
  have pair : postingPtr.eval c.mem=posting := by simp [postingPtr,physical,posting,axis,cell,Expr.eval,Op.nat,c59,c37,c42]
  have aR : 128 < R := by omega
  have small : postingPtr.small R c.mem := ⟨⟨atReg c (by decide) bFit c59,aR⟩,⟨atReg c (by decide) bankFit c37,⟨aR,atReg c (by decide) iR c42⟩⟩⟩
  have t4 : BEval R (.store postingPtr (getField 3)) c 1 d := storeVal c (by unfold posting axis cell;omega) pair col3.2 small col3.1
  have sep := separate i hi
  have frame1 : p≠posting := by dsimp [p];omega
  have frame2 : p+1≠posting := by dsimp [p];omega
  refine ⟨d,.seq t0 (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.skip _))))),?_,?_,?_,rfl,rfl,?_⟩
  · rw [keep c _ _ p frame1,keep a _ _ p (by omega)];simp [a,NatState.put,e]
  · rw [keep c _ _ (p+1) frame2];simp [c,NatState.put,e]
  · simp [d,NatState.put,posting,e]
  · exact fun j r1 r2 k1 k2 k3=>(keep _ _ _ _ k3).trans ((keep _ _ _ _ k2).trans ((keep _ _ _ _ k1).trans ((keep _ _ _ _ r2).trans (keep _ _ _ _ r1))))

private theorem transport {back R b bank input dest xs} {s d : NatState} (h : NativePublishTerminalCatalog.Input back R b bank input dest xs s)
    (frame : ∀j,j≠41 → j≠42 → j≠43 → untouched b bank dest xs.length j → d.mem j=s.mem j) : NativePublishTerminalCatalog.Input back R b bank input dest xs d := by
  have low (j : ℕ) (lo : j < 64) (a : j≠41) (c : j≠42) (D : j≠43) : d.mem j=s.mem j := by
    refine frame j a c D ⟨.inl (by have z:=h.keys.1;omega),?_⟩
    intro i hi;unfold axis cell;omega
  have high (j : ℕ) (h : 128 ≤ j) (safe : untouched b bank dest xs.length j) : d.mem j=s.mem j := frame j (by omega) (by omega) (by omega) safe
  refine ⟨h.arena,h.bankFit,h.refs,h.keys,
    (low _ (by decide) (by decide) (by decide) (by decide)).trans h.regBase,
    (low _ (by decide) (by decide) (by decide) (by decide)).trans h.regBank,
    (low _ (by decide) (by decide) (by decide) (by decide)).trans h.regInput,
    (low _ (by decide) (by decide) (by decide) (by decide)).trans h.regLength,
    (low _ (by decide) (by decide) (by decide) (by decide)).trans h.regDest,
    ?_,?_,h.refsFrame,h.descFrame,h.separate⟩
  · intro j hj
    have bound : j < xs.length := by simpa [references] using hj
    exact (high _ (by have z:=h.refs.1;omega) (h.refsFrame j bound)).trans (h.pointers j hj)
  · intro e he
    obtain ⟨lo,cap,words,fit⟩:=h.records e he
    refine ⟨lo,cap,?_,fit⟩
    intro j hj
    have bound : j < 4 := hj
    exact (high _ (by omega) (h.descFrame e he j bound)).trans (words j hj)

private def Prefix (b bank dest : ℕ) (xs : List Entry) (i : ℕ) (m : ℕ→ℕ) :=
  ∀ j (hj : j < xs.length),j < i → m (dest+2*j)=xs[j].key.vector ∧ m (dest+2*j+1)=xs[j].key.slices.length ∧ m (axis b bank j)=xs[j].owner

private theorem axisDistinct (b bank j i : ℕ) (ne : j≠i) : axis b bank j≠axis b bank i := by
  simp [axis,cell,Nat.pair_eq_pair,ne]

private theorem iterate (back : Bool) (R b bank input dest : ℕ) (xs : List Entry) (s : NatState) (i : ℕ)
    (hin : NativePublishTerminalCatalog.Input back R b bank input dest xs s) (fit : i ≤ xs.length) (cursor : s.mem 42=i) (written : Prefix b bank dest xs i s.mem) :
    ∃ d,BEval R (.whileLt (reg 42) (reg 39) (.seq one (incr 42))) s (7*(xs.length-i)+1) d ∧ Input back R b bank input dest xs d ∧
      Prefix b bank dest xs xs.length d.mem ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j≠41 → j≠42 → j≠43 → untouched b bank dest xs.length j → d.mem j=s.mem j := by
  have cap : xs.length < R := by have z:=hin.refs.2;omega
  have test : (reg 42).small R s.mem ∧ (reg 39).small R s.mem := ⟨atReg s (by decide) (by omega) cursor,atReg s (by decide) cap hin.regLength⟩
  by_cases live : i < xs.length
  · obtain ⟨u,run,first,second,id,ui,uo,uf⟩:=emitEntry back R b bank input dest xs s hin i live cursor
    let v:=u.put 42 (i+1)
    have iR : i+1 < R := by omega
    have u42 : u.mem 42=i := (uf _ (by decide) (by decide) (by have z:=hin.keys.1;omega) (by have z:=hin.keys.1;omega)
      (by unfold axis cell;omega)).trans cursor
    have next : BEval R (incr 42) u 1 v := setVal u ⟨atReg u (by decide) (by omega) u42,by change 1 < R;omega⟩
      (by change u.mem 42+1=i+1;rw [u42])
    have vf (j : ℕ) (a0 : j≠41) (a1 : j≠42) (a2 : j≠43) (safe : untouched b bank dest xs.length j) : v.mem j=s.mem j := by
      obtain ⟨f0,f1,f2⟩:=protectedNot b bank dest xs.length j i safe live
      exact (keep _ _ _ _ a1).trans (uf _ a0 a2 f0 f1 f2)
    have child := transport hin vf
    have nextPrefix : Prefix b bank dest xs (i+1) v.mem := by
      intro j hj ji
      have rowLo := hin.keys.1
      have axisLo : 128 ≤ axis b bank j := by unfold axis cell;omega
      by_cases eq : j=i
      · subst j
        exact ⟨(keep _ _ _ _ (by omega)).trans first,(keep _ _ _ _ (by omega)).trans second,(keep _ _ _ _ (by omega)).trans id⟩
      · have early : j < i := by omega
        have prev := written j hj early
        have a := hin.separate i live
        have b0 := hin.separate j hj
        refine ⟨?_,?_,?_⟩
        · exact (keep _ _ _ _ (by omega)).trans ((uf _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans prev.1)
        · exact (keep _ _ _ _ (by omega)).trans ((uf _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans prev.2.1)
        · exact (keep _ _ _ _ (by omega)).trans ((uf _ (by omega) (by omega) (by omega) (by omega) (axisDistinct b bank _ _ eq)).trans prev.2.2)
    have v42 : v.mem 42=i+1 := by simp [v,NatState.put]
    obtain ⟨d,more,good,rows,di,doo,df⟩:=iterate back R b bank input dest xs v (i+1) child (by omega) v42 nextPrefix
    have advance : (reg 42).eval s.mem < (reg 39).eval s.mem := by change s.mem 42 < s.mem 39;rw [cursor,hin.regLength];exact live
    have total : 7*(xs.length-i)+1=1+(5+1)+(7*(xs.length-(i+1))+1) := by omega
    refine ⟨d,total.symm ▸ .more test advance (.seq run next) more,good,rows,di.trans ui,doo.trans uo,?_⟩
    exact fun j a0 a1 a2 safe=>(df j a0 a1 a2 safe).trans (vf j a0 a1 a2 safe)
  · have eq : i=xs.length := by omega
    have stop : (reg 39).eval s.mem  ≤  (reg 42).eval s.mem := by change s.mem 39 ≤ s.mem 42;rw [cursor,hin.regLength,eq]
    have tr : BEval R (.whileLt (reg 42) (reg 39) (.seq one (incr 42))) s 1 s := .stop test stop
    refine ⟨s,by simpa [eq] using tr,hin,?_,rfl,rfl,fun _ _ _ _ _=>rfl⟩
    rwa [eq] at written
termination_by xs.length-i
decreasing_by omega

theorem solution : NativePublishTerminalCatalog.Spec := by
  refine ⟨?_,?_⟩
  · intro back R b bank input dest xs s ready
    let a:=s.put 42 0
    have big : 0 < R := by have h:=ready.refs.2;omega
    have init : BEval R (.set 42 0) s 1 a := .set big
    have af (j : ℕ) (h : j≠42) : a.mem j=s.mem j := keep _ _ _ _ h
    have readyA := transport ready (fun j _ h _ _=>af j h)
    have a42 : a.mem 42=0 := by simp [a,NatState.put]
    have empty : Prefix b bank dest xs 0 a.mem := by intro j h impossible;omega
    obtain ⟨v,tr,model,out,vi,vo,vf⟩:=iterate back R b bank input dest xs a 0 readyA (Nat.zero_le _) a42 empty
    let d:=v.put 38 bank
    have done : BEval R (.set 38 (reg 37)) v 1 d := setVal v (atReg v (by decide) model.bankFit model.regBank) model.regBank
    have prog : BEval R program s (7*xs.length+3) d := by
      have run : BEval R program s ((1+(7*(xs.length-0)+1))+1) d := .seq (.seq init tr) done
      have time : (1+(7*(xs.length-0)+1))+1=7*xs.length+3 := by omega
      exact time ▸ run
    refine ⟨d,prog,?_,?_,(keep _ _ _ _ (by decide)).trans model.regBase,by simp [d,NatState.put],
      (keep _ _ _ _ (by decide)).trans model.regLength,vi,vo,?_⟩
    · intro i x storedX
      obtain ⟨idx,eq⟩:=List.getElem?_eq_some_iff.mp storedX
      have hi : i < xs.length := by simpa using idx
      have val : xs[i].row=x := by simpa using eq
      have h := out i hi hi
      have lo:=ready.keys.1
      refine ⟨?_,?_⟩
      · rw [←val,Nat.add_zero];exact (keep _ _ _ _ (by omega)).trans h.1
      · rw [←val];exact (keep _ _ _ _ (by omega)).trans h.2.1
    · intro i idx
      have hi : i < xs.length := by simpa using idx
      have lo : 128 ≤ axis b bank i := by unfold axis cell;omega
      simpa only [List.getElem_map] using (keep _ _ _ _ (by omega : axis b bank i≠38)).trans (out i hi hi).2.2
    · intro j j38 j41 j42 j43 safe
      exact (keep _ _ _ _ j38).trans ((vf j j41 j42 j43 safe).trans (af j j42))
  · dsimp [NativePublishTerminalCatalog.program,NativePublishTerminalCatalog.loop,one,forUp,incr,physical,NativePublishTerminalCatalog.index,rowPtr,postingPtr,getField,cmds,Cmd.room,Expr.need]
    norm_num

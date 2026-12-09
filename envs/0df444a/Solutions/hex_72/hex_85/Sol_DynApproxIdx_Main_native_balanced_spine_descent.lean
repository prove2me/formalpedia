-- Prove2me | solution 1 for DynApproxIdx.Main.native_balanced_spine_descent
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:35:22.803094+00:00
-- url     : https://prove2.me/submissions/02470fc1-0738-47bb-8d5f-cd19b3356c66

import Definitions.hex_8a.hex_32.Def_DynApproxIdx_Main_NativeSpineDescent

open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM
open RangeTree.RAM.Expr (reg)

private theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
private theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
private theorem monotoneStack {B R top later m m' p} (xs : List Node) (ok : stacked B R top m p xs)
    (le : top≤later) (same : ∀j,128≤j → j<top → m' j=m j) : stacked B R later m' p xs := by
  induction xs generalizing p with
  | nil => exact ok
  | cons t ts ih =>
    obtain ⟨hb,he,h,s⟩ := ok
    refine ⟨hb,by omega,?_,?_⟩
    · rw [same (p+1) (by omega) (by omega)]; exact monotonePlaced _ h le same
    · rw [same p hb (by omega)]; exact ih s

private theorem stackBound {B R top m p} (ts : List Node) (st : stacked B R top m p ts) : p≤top := by
  cases ts with
  | nil => change p=0 at st; omega
  | cons t ts => exact Nat.le_trans (Nat.le_add_right p 2) st.2.1

private theorem pushReg {R B top} (s : NatState) (p : ℕ) (t : Node) (h : placed B R top s.mem p (encode t)) :
    placed B R top (s.put 15 p).mem ((s.put 15 p).mem 15) (encode t) ∧
    ∀j,j≠15 → (s.put 15 p).mem j=s.mem j := by
  refine ⟨?_,fun j away => by simp [NatState.put,Function.update_of_ne away]⟩
  rw [show (s.put 15 p).mem 15=p by simp [NatState.put]]
  exact monotonePlaced _ h le_rfl (fun j hj _ => by simp [NatState.put,Function.update_of_ne (by omega : j≠15)])

private theorem readCell {R} (s : NatState) (j : ℕ) (jp : j<R) (low : 128 ≤ s.mem 15) (up : s.mem 15<R)
    (data : s.mem (s.mem 15+j)<R) : (cell 15 j).small R s.mem := by
  exact ⟨⟨⟨Or.inl (by decide),up⟩,jp⟩,Or.inr (by change 128 ≤ s.mem 15+j; omega),data⟩

private theorem choose {R B top h} (rev : Bool) (s : NatState) (t : Node) (ok : Good orderOps (h+1) t)
    (cap : top<R) (root : placed B R top s.mem (s.mem 15) (encode t)) :
    ∃ (cost : ℕ) (d : NatState),cost≤2 ∧ BEval R (descendChild rev) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      placed B R top d.mem (d.mem 15) (encode (deeper rev t)) ∧ ∀j,j≠15 → d.mem j=s.mem j := by
  let p := s.mem 15
  have g := before _ root
  have big : 128≤p := g.1
  have endP : p+13≤top := g.2
  have gt : 9<R := by omega
  cases ok with
  | @two _ a b ha hb =>
    have root' : placed B R top s.mem p (.fork 2 (encode a) (encode b)) := root
    obtain ⟨_,_,fields,l,r⟩ := root'
    have degree : s.mem (p+7)=2 := fields 7
    have ts : (cell 15 7).small R s.mem := readCell (R:=R) s 7 (by omega) big (by omega) (by change s.mem (p+7)<R; omega)
    have cmp : (cell 15 7).eval s.mem=2 := degree
    cases rev with
    | true =>
      let ptr := s.mem (p+5)
      have bound := (before _ l).2
      have sm := readCell (R:=R) s 5 (by omega) big (by omega) (by change ptr<R; change ptr+13≤top at bound; omega)
      have steps : BEval R (descendChild true) s 1 (s.put 15 ptr) := .set sm
      exact ⟨1,s.put 15 ptr,by decide,steps,rfl,rfl,pushReg s ptr a l⟩
    | false =>
      let ptr := s.mem (p+6)
      have bound := (before _ r).2
      have sm := readCell (R:=R) s 6 (by omega) big (by omega) (by change ptr<R; change ptr+13≤top at bound; omega)
      have steps : BEval R (descendChild false) s 2 (s.put 15 ptr) := .yes ⟨ts,by change 3<R;omega⟩
        (by change (cell 15 7).eval s.mem<3; omega) (.set sm)
      exact ⟨2,s.put 15 ptr,by decide,steps,rfl,rfl,pushReg s ptr b r⟩
  | @three _ a b c ha hb hc =>
    have root' : placed B R top s.mem p (.fork 3 (encode a) (.fork 2 (encode b) (encode c))) := root
    obtain ⟨_,_,fields,l,bc⟩ := root'
    have degree : s.mem (p+7)=3 := fields 7
    have ts : (cell 15 7).small R s.mem := readCell (R:=R) s 7 (by omega) big (by omega) (by change s.mem (p+7)<R;omega)
    have cmp : (cell 15 7).eval s.mem=3 := degree
    cases rev with
    | true =>
      let ptr := s.mem (p+5)
      have bound := (before _ l).2
      have sm := readCell (R:=R) s 5 (by omega) big (by omega) (by change ptr<R; change ptr+13≤top at bound; omega)
      have steps : BEval R (descendChild true) s 1 (s.put 15 ptr) := .set sm
      exact ⟨1,s.put 15 ptr,by decide,steps,rfl,rfl,pushReg s ptr a l⟩
    | false =>
      let middle := s.mem (p+6)
      have mid := before _ bc
      have midLo : 128 ≤ middle := mid.1
      have midEnd : middle+13≤top := mid.2
      let ptr := s.mem (middle+6)
      have r : placed B R top s.mem ptr (encode c) := bc.2.2.2.2
      have bound : ptr+13≤top := (before _ r).2
      have sm := readCell (R:=R) s 6 (by omega) big (by omega) (by change middle<R; omega)
      have next : (Expr.load (cell 15 6+6)).small R s.mem := ⟨⟨sm,by change 6<R;omega⟩,
        Or.inr (by change 128 ≤ middle+6; omega),by change ptr<R;omega⟩
      have steps : BEval R (descendChild false) s 2 (s.put 15 ptr) := .no ⟨ts,by change 3<R;omega⟩
        (by change 3≤(cell 15 7).eval s.mem; omega) (.set next)
      exact ⟨2,s.put 15 ptr,by decide,steps,rfl,rfl,pushReg s ptr c r⟩

private theorem downStep {R B top h f} (rev : Bool) (s : NatState) (tree : Node) (parents : List Node)
    (ok : Good orderOps (h+1) tree) (cap : top+2<R) (free : s.mem 6=top) (counter : s.mem 17=f+1)
    (countFit : f+1<R) (root : placed B R top s.mem (s.mem 15) (encode tree))
    (stack : stacked B R top s.mem (s.mem 19) parents) :
    ∃ (cost : ℕ) (d : NatState),cost≤7 ∧ BEval R (descendBody rev) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+2 ∧ d.mem 17=f ∧ placed B R (top+2) d.mem (d.mem 15) (encode (deeper rev tree)) ∧
      stacked B R (top+2) d.mem (d.mem 19) (tree::parents) ∧
      ∀j,j∉descentRegisters → (j<top ∨ top+2≤j) → d.mem j=s.mem j := by
  have p := before _ root
  have big : 128 ≤ top := by omega
  have link := stackBound parents stack
  let t1 := s.put top (s.mem 19)
  let t2 := t1.put (top+1) (s.mem 15)
  let t3 := t2.put 19 top
  let t4 := t3.put 6 (top+2)
  have t1away (j : ℕ) (hj : j≠top) : t1.mem j=s.mem j := by simp [t1,NatState.put,Function.update_of_ne hj]
  have t2away (j : ℕ) (hj : j≠top+1) : t2.mem j=t1.mem j := by simp [t2,NatState.put,Function.update_of_ne hj]
  have t3away (j : ℕ) (hj : j≠19) : t3.mem j=t2.mem j := by simp [t3,NatState.put,Function.update_of_ne hj]
  have t4away (j : ℕ) (hj : j≠6) : t4.mem j=t3.mem j := by simp [t4,NatState.put,Function.update_of_ne hj]
  have reg6a : t1.mem 6=top := (t1away 6 (by omega)).trans free
  have reg6b : t2.mem 6=top := (t2away 6 (by omega)).trans reg6a
  have reg6c : t3.mem 6=top := (t3away 6 (by decide)).trans reg6b
  have reg15a : t1.mem 15=s.mem 15 := t1away _ (by omega)
  have a : BEval R (.store (reg 6) (reg 19)) s 1 t1 := by
    change BEval _ _ _ _ (s.put top (s.mem 19)); rw [←free]
    exact .store ⟨Or.inl (by decide),by omega⟩ (Or.inr (by change 128 ≤ s.mem 6;omega))
      ⟨Or.inl (by decide),by omega⟩
  have b : BEval R (.store (reg 6+1) (reg 15)) t1 1 t2 := by
    change BEval _ _ _ _ (t1.put (top+1) (s.mem 15));rw [←reg6a,←reg15a]
    exact .store ⟨⟨Or.inl (by decide),by omega⟩,by change 1<R;omega⟩
      (Or.inr (by change 128 ≤ t1.mem 6+1;omega)) ⟨Or.inl (by decide),by omega⟩
  have c : BEval R (.set 19 (reg 6)) t2 1 t3 := by
    change BEval _ _ _ _ (t2.put 19 top);rw [←reg6b];exact .set ⟨Or.inl (by decide),by omega⟩
  have d : BEval R (.set 6 (reg 6+2)) t3 1 t4 := by
    change BEval _ _ _ _ (t3.put 6 (top+2));rw [←reg6c]
    exact .set ⟨⟨Or.inl (by decide),by omega⟩,by change 2<R;omega⟩
  have frame (j : ℕ) (a6 : j≠6) (a19 : j≠19) (aj : j≠top) (bj : j≠top+1) : t4.mem j=s.mem j :=
    (t4away j a6).trans ((t3away j a19).trans ((t2away j bj).trans (t1away j aj)))
  have old (j : ℕ) (hj : 128 ≤ j) (ht : j<top) : t4.mem j=s.mem j := frame j (by omega) (by omega) (by omega) (by omega)
  have r15 : t4.mem 15=s.mem 15 := frame _ (by decide) (by decide) (by omega) (by omega)
  have r17 : t4.mem 17=s.mem 17 := frame _ (by decide) (by decide) (by omega) (by omega)
  have r19 : t4.mem 19=top := by rw [t4away _ (by decide)];simp [t3,NatState.put]
  have r6 : t4.mem 6=top+2 := by simp [t4,NatState.put]
  have prev : t4.mem top=s.mem 19 := by rw [t4away _ (by omega),t3away _ (by omega),t2away _ (by omega)];simp [t1,NatState.put]
  have saved : t4.mem (top+1)=s.mem 15 := by rw [t4away _ (by omega),t3away _ (by omega)];simp [t2,NatState.put]
  have savedRoot := monotonePlaced _ root (show top≤top+2 by omega) old
  have chain : stacked B R (top+2) t4.mem top (tree::parents) := by
    refine ⟨big,le_rfl,?_,?_⟩
    · rw [saved];exact savedRoot
    · rw [prev];exact monotoneStack _ stack (by omega) old
  obtain ⟨n,u,hn,step,ui,uo,focus,uf⟩ := choose rev t4 tree ok cap (r15 ▸ savedRoot)
  have uq : u.mem 17=f+1 := (uf 17 (by decide)).trans (r17.trans counter)
  let v := u.put 17 f
  have fin : BEval R (.set 17 (reg 17-1)) u 1 v := by
    change BEval _ _ _ _ (u.put 17 f);rw [show f=u.mem 17-1 by omega]
    exact .set ⟨⟨Or.inl (by decide),by omega⟩,by change 1<R;omega⟩
  have vf (j : ℕ) (hj : j≠17) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne hj]
  have allHeap (j : ℕ) (hj : 128 ≤ j) (_ : j<top+2) : v.mem j=t4.mem j := (vf j (by omega)).trans (uf j (by omega))
  have total : BEval R (descendBody rev) s (1+(1+(1+(1+(n+1))))) v := .seq a (.seq b (.seq c (.seq d (.seq step fin))))
  refine ⟨_,v,by omega,total,ui,uo,(vf 6 (by decide)).trans ((uf 6 (by decide)).trans r6),by simp [v,NatState.put],?_,?_,?_⟩
  · rw [vf 15 (by decide)];exact monotonePlaced _ focus le_rfl (fun j hj _ => vf j (by omega))
  · rw [vf 19 (by decide),uf 19 (by decide),r19];exact monotoneStack _ chain le_rfl allHeap
  · intro j nr range
    simp [descentRegisters] at nr
    exact (vf j (by tauto)).trans ((uf j (by tauto)).trans (frame j (by tauto) (by tauto) (by omega) (by omega)))

private theorem descentGood {h} (rev : Bool) (x : Node) (ok : Good orderOps (h+1) x) : Good orderOps h (deeper rev x) := by
  cases ok <;> cases rev <;> assumption

private theorem loop {R B} (rev : Bool) (f : ℕ) (top h : ℕ) (tree : Node) (parents : List Node) (s : NatState)
    (ok : Good orderOps h tree) (levels : f≤h) (cap : top+2*f<R) (free : s.mem 6=top) (counter : s.mem 17=f)
    (root : placed B R top s.mem (s.mem 15) (encode tree)) (stack : stacked B R top s.mem (s.mem 19) parents) :
    ∃ (cost : ℕ) (d : NatState),cost≤8*f+1 ∧ BEval R (descend rev) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+2*f ∧ d.mem 17=0 ∧ placed B R (top+2*f) d.mem (d.mem 15) (encode (spineRoute rev f tree).1) ∧
      stacked B R (top+2*f) d.mem (d.mem 19) ((spineRoute rev f tree).2++parents) ∧
      ∀j,j∉descentRegisters → (j<top ∨ top+2*f≤j) → d.mem j=s.mem j := by
  induction f generalizing top h tree parents s with
  | zero =>
    refine ⟨1,s,by omega,.stop ⟨by change 0<R;omega,⟨Or.inl (by decide),by omega⟩⟩ (by change s.mem 17≤0;omega),
      rfl,rfl,by simpa using free,counter,?_,?_,fun _ _ _ => rfl⟩
    · simpa [spineRoute] using root
    · simpa [spineRoute] using stack
  | succ f ih =>
    obtain ⟨h,rfl⟩ : ∃h',h=h'+1 := ⟨h-1,by omega⟩
    obtain ⟨c,u,hc,step,ui,uo,u6,u17,focus,st,saved⟩ := downStep rev s tree parents ok (by omega) free counter (by omega) root stack
    obtain ⟨n,d,hn,tail,di,do',d6,d17,finalTree,finalStack,out⟩ := ih (top+2) h (deeper rev tree) (tree::parents) u
      (descentGood rev tree ok) (by omega) (by omega) u6 u17 focus st
    have bound : top+2+2*f=top+2*(f+1) := by omega
    generalize e : spineRoute rev f (deeper rev tree) = route at finalTree finalStack
    obtain ⟨x,route⟩ := route
    refine ⟨_,d,by omega,.more ⟨by change 0<R;omega,⟨Or.inl (by decide),by omega⟩⟩ (by change 0<s.mem 17;omega) step tail,
      di.trans ui,do'.trans uo,d6.trans bound,d17,?_,?_,?_⟩
    · simpa [spineRoute,e,bound] using finalTree
    · simpa [spineRoute,e,bound,List.append_assoc] using finalStack
    · intro j nr range
      exact (out j nr (by omega)).trans (saved j nr (by omega))

theorem solution : NativeSpineDescentSpec := by
  refine ⟨fun rev R B top f h tree parents s => loop (R:=R) (B:=B) rev f top h tree parents s,?_⟩
  intro rev
  cases rev <;> dsimp [descend,descendBody,descendChild,cell,pointer,Cmd.room,Expr.need] <;> repeat' apply And.intro
  all_goals decide

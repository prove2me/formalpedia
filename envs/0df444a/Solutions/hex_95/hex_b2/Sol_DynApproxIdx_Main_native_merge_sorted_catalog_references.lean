-- Prove2me | solution 1 for DynApproxIdx.Main.native_merge_sorted_catalog_references
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:38:21.526078+00:00
-- url     : https://prove2.me/submissions/fc6e9191-8bca-4341-b1b2-a3806351fed5

import Definitions.hex_9f.hex_ae.Def_DynApproxIdx_Main_NativeMergeCatalog
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeNumericFormation NativeMergeCatalog
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 4200000

private theorem keep (s : NatState) (p v j : ℕ) (h : j≠p) : (s.put p v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne h]
private theorem atReg {R r v : ℕ} (s : NatState) (lo : r < 64) (fit : v < R) (eq : s.mem r=v) : (reg r).small R s.mem :=
  ⟨.inl lo,eq.trans_lt fit⟩
private theorem setVal {R r v : ℕ} {e : Expr} (s : NatState) (h : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by rw [←eq];exact .set h
private theorem storeVal {R p v : ℕ} {a e : Expr} (s : NatState) (lo : 128 ≤ p) (ad : a.eval s.mem=p) (val : e.eval s.mem=v)
    (sa : a.small R s.mem) (se : e.small R s.mem) : BEval R (.store a e) s 1 (s.put p v) := by
  have h : Outside 64 (a.eval s.mem) := by rw [ad];exact .inr lo
  rw [←ad,←val];exact .store sa h se

private theorem move (m : Model) (r p q x : ℕ) (s : NatState) (stable : Stable m)
    (rs : r=60 ∨ r=61) (glo : 128 ≤ m.g) (gFit : m.g+13 < m.R) (pLo : 128 ≤ p) (qLo : 128 ≤ q)
    (pFit : p+1 < m.R) (qFit : q+1 < m.R) (xf : x < m.R) (notQ : q≠m.g+12) (puttable : m.writable q)
    (ok : m.valid s) (g : s.mem 6=m.g) (src : s.mem r=p) (target : s.mem (m.g+12)=q) (pick : s.mem p=x) :
    ∃ d,BEval m.R (takeOne r) s 3 d ∧ m.valid d ∧ d.mem r=p+1 ∧ d.mem (m.g+12)=q+1 ∧ d.mem q=x ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠r → j≠m.g+12 → j≠q → d.mem j=s.mem j := by
  let a:=s.put q x
  let b:=a.put r (p+1)
  let d:=b.put (m.g+12) (q+1)
  have capR : r < 64 := by rcases rs with rfl|rfl <;> decide
  have evalSlot : (NativeRopePrefix.slot 12).eval s.mem=m.g+12 := by change s.mem 6+12=m.g+12;rw [g]
  have slotSm : (NativeRopePrefix.slot 12).small m.R s.mem := ⟨atReg s (by decide) (by omega) g,by change 12 < m.R;omega⟩
  have destEq : dest.eval s.mem=q := by change s.mem ((NativeRopePrefix.slot 12).eval s.mem)=q;rw [evalSlot,target]
  have destSm : dest.small m.R s.mem := by
    refine ⟨slotSm,?_,?_⟩
    · rw [evalSlot];exact .inr (by omega)
    · rw [evalSlot,target];omega
  have valSm : (.load (reg r) : Expr).small m.R s.mem := by
    refine ⟨atReg s capR (by omega) src,?_,?_⟩
    · change Outside 64 (s.mem r);rw [src];exact .inr pLo
    · change s.mem (s.mem r) < m.R;rw [src,pick];exact xf
  have t0 : BEval m.R (.store dest (.load (reg r))) s 1 a := storeVal s qLo destEq
    (by change s.mem (s.mem r)=x;rw [src,pick]) destSm valSm
  have aR : a.mem r=p := (keep _ _ _ _ (by omega)).trans src
  have t1 : BEval m.R (incr r) a 1 b := setVal a ⟨atReg a capR (by omega) aR,by change 1 < m.R;omega⟩
    (by change a.mem r+1=p+1;rw [aR])
  have b6 : b.mem 6=m.g := (keep _ _ _ _ (by rcases rs with rfl|rfl <;> decide)).trans ((keep _ _ _ _ (by omega)).trans g)
  have bp : b.mem (m.g+12)=q := (keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans target)
  have bSlot : (NativeRopePrefix.slot 12).eval b.mem=m.g+12 := by change b.mem 6+12=m.g+12;rw [b6]
  have bSm : (NativeRopePrefix.slot 12).small m.R b.mem := ⟨atReg b (by decide) (by omega) b6,by change 12 < m.R;omega⟩
  have bDst : dest.small m.R b.mem := by
    refine ⟨bSm,?_,?_⟩
    · rw [bSlot];exact .inr (by omega)
    · rw [bSlot,bp];omega
  have t2 : BEval m.R (NativeRopePrefix.put 12 (dest+1)) b 1 d := storeVal b (by omega) bSlot
    (by change b.mem ((NativeRopePrefix.slot 12).eval b.mem)+1=q+1;rw [bSlot,bp]) bSm ⟨bDst,by change 1 < m.R;omega⟩
  have av : m.valid a := stable s q x ok (.inr (.inr (.inr puttable)))
  have bv : m.valid b := stable a r (p+1) av (rs.elim Or.inl (fun h=>.inr (.inl h)))
  have dv : m.valid d := stable b _ _ bv (.inr (.inr (.inl rfl)))
  refine ⟨d,.seq t0 (.seq t1 (.seq t2 (.skip _))),dv,?_,?_,?_,rfl,rfl,?_⟩
  · rw [keep b _ _ r (by omega)];simp [b,NatState.put]
  · simp [d,NatState.put]
  · rw [keep b _ _ q notQ,keep a _ _ q (by omega)];simp [a,NatState.put]
  · exact fun j ar ag aq=>(keep _ _ _ _ ag).trans ((keep _ _ _ _ ar).trans (keep _ _ _ _ aq))

private theorem preserved {p : ℕ} {s d : NatState} {xs : List ℕ}
    (arr : wordsAt s.mem p xs) (frame : ∀j,p ≤ j → j < p+xs.length → d.mem j=s.mem j) : wordsAt d.mem p xs := by
  intro i hi;exact (frame _ (by omega) (by omega)).trans (arr i hi)
private theorem headValue {m : ℕ→ℕ} {p x : ℕ} {xs : List ℕ} (arr : wordsAt m p (x::xs)) : m p=x := by
  simpa using arr 0 (by simp)
private theorem tailArray {m : ℕ→ℕ} {p x : ℕ} {xs : List ℕ} (arr : wordsAt m p (x::xs)) : wordsAt m (p+1) xs := by
  intro i hi
  have pos : i+1 < (x::xs).length := by simp;omega
  have v := arr (i+1) pos
  rw [getElem!_pos (x::xs) _ pos,List.getElem_cons_succ] at v
  rw [getElem!_pos xs _ hi]
  simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using v

private theorem moveLayout (m : Model) (a b q : ℕ) (x : ℕ) (xs ys : List ℕ)
    (h : Layout m a b q (x::xs) ys) : Layout m (a+1) b (q+1) xs ys := by
  obtain ⟨lo,cap,la,lb,lq,ca,cb,cq,fit,aa,ab,aq⟩:=h
  have ar : a+(x::xs).length=a+1+xs.length := by simp;omega
  have size : q+count (x::xs) ys=q+1+count xs ys := by simp [count];omega
  refine ⟨lo,cap,by omega,lb,by omega,by omega,cb,by omega,⟨fun z hz=>fit.1 z (List.mem_cons_of_mem _ hz),fit.2⟩,?_,?_,?_⟩
  · intro j low high
    have g:=aa j (by omega) (by omega)
    exact ⟨g.1,g.2.1,g.2.2.elim (fun v=>.inl (by omega)) (fun v=>.inr (by omega))⟩
  · intro j low high
    have g:=ab j low high
    exact ⟨g.1,g.2.1,g.2.2.elim (fun v=>.inl (by omega)) (fun v=>.inr (by omega))⟩
  · exact fun j a b=>aq j (by omega) (by omega)

private theorem swapLayout (m : Model) (l r q : ℕ) (xs ys : List ℕ) (h : Layout m l r q xs ys) : Layout m r l q ys xs := by
  unfold NativeMergeCatalog.Layout count at h ⊢
  rw [Nat.add_comm ys.length xs.length]
  tauto

private def first (flip : Bool) : ℕ := if flip then 61 else 60
private def second (flip : Bool) : ℕ := if flip then 60 else 61
private def firstEnd (flip : Bool) : ℕ := if flip then 63 else 62
private def secondEnd (flip : Bool) : ℕ := if flip then 62 else 63
private def Live (flip : Bool) (m : Model) (l r q : ℕ) (xs ys : List ℕ) (s : NatState) :=
  m.valid s ∧ s.mem 6=m.g ∧ s.mem (first flip)=l ∧ s.mem (second flip)=r ∧
  s.mem (firstEnd flip)=l+xs.length ∧ s.mem (secondEnd flip)=r+ys.length ∧ s.mem (m.g+12)=q ∧
  wordsAt s.mem l xs ∧ wordsAt s.mem r ys

private theorem emitFirst (m : Model) (flip : Bool) (l r q x : ℕ) (xs ys : List ℕ) (s : NatState)
    (stable : Stable m) (layout : Layout m l r q (x::xs) ys) (st : Live flip m l r q (x::xs) ys s) :
    ∃ d,BEval m.R (takeOne (first flip)) s 3 d ∧ Live flip m (l+1) r (q+1) xs ys d ∧
      d.mem q=x ∧ d.input=s.input ∧ d.output=s.output ∧ Frame m q 1 s d := by
  obtain ⟨gl,gR,ll,rl,ql,lR,rR,qR,fit,larr,rarr,warr⟩:=layout
  obtain ⟨valid,g,lp,rp,le,re,out,L,Y⟩:=st
  have lpos : l+1 < m.R := by simp at lR;omega
  have ct : 0 < count (x::xs) ys := by simp [count]
  obtain ⟨qh,qgood,qw⟩:=warr q le_rfl (by omega)
  have w : first flip=60 ∨ first flip=61 := by cases flip <;> decide
  obtain ⟨d,run,ok,start,last,dq,di,doo,frame⟩:=move m (first flip) l q x s stable w gl gR ll ql lpos (by omega)
    (fit.1 _ (by simp)) qgood qw valid g lp out (headValue L)
  have fr (j : ℕ) (h : j < 60) : d.mem j=s.mem j := frame j (by cases flip <;> simp [first] <;> omega) (by omega) (by omega)
  have pointer (j : ℕ) (h : j∈[second flip,firstEnd flip,secondEnd flip]) : d.mem j=s.mem j := by
    have bound : j < 64 ∧ j≠first flip := by
      cases flip
      · simp [first,second,firstEnd,secondEnd] at h ⊢;rcases h with rfl|rfl|rfl <;> decide
      · simp [first,second,firstEnd,secondEnd] at h ⊢;rcases h with rfl|rfl|rfl <;> decide
    exact frame j bound.2 (by omega) (by omega)
  have left : wordsAt d.mem (l+1) xs := preserved (tailArray L) (fun j lo hi=>by
    obtain ⟨_,h0,h1⟩:=larr j (by omega) (by simp;omega)
    exact frame j (by cases flip <;> simp [first] <;> omega) h0 (by unfold outside at h1;omega))
  have right : wordsAt d.mem r ys := preserved Y (fun j lo hi=>by
    obtain ⟨_,h0,h1⟩:=rarr j lo hi
    exact frame j (by cases flip <;> simp [first] <;> omega) h0 (by unfold outside at h1;omega))
  refine ⟨d,run,⟨ok,(fr _ (by decide)).trans g,start,(pointer _ (by simp)).trans rp,?_,(pointer _ (by simp)).trans re,last,left,right⟩,
    dq,di,doo,?_⟩
  · have p := (pointer (firstEnd flip) (by simp)).trans le
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using p
  · intro j held lo work h
    exact frame j (by cases flip <;> simp [first] <;> omega) work (by unfold outside at h;omega)

private theorem inherit (m : Model) (l r q : ℕ) (xs ys : List ℕ) (s d : NatState)
    (layout : Layout m l r q xs ys) (st : Ready m l r q xs ys s) (ok : m.valid d) (frame : ∀j,m.kept j → d.mem j=s.mem j) :
    Ready m l r q xs ys d := by
  obtain ⟨_,g,s0,s1,e0,e1,out,L,Y⟩:=st
  obtain ⟨_,_,_,_,_,_,_,_,_,la,ra,_⟩:=layout
  have reg (j : ℕ) (h : 60 ≤ j ∧ j ≤ 63) := frame j (.inr (.inr (.inr h)))
  exact ⟨ok,(frame _ (.inr (.inl rfl))).trans g,(reg _ (by decide)).trans s0,(reg _ (by decide)).trans s1,(reg _ (by decide)).trans e0,
    (reg _ (by decide)).trans e1,(frame _ (.inr (.inr (.inl rfl)))).trans out,
    preserved L (fun j lo hi=>frame j (.inl (la j lo hi).1)),preserved Y (fun j lo hi=>frame j (.inl (ra j lo hi).1))⟩

private structure Changed (m : Model) (l r q : ℕ) (xs ys : List ℕ) (s : NatState) where
  word : ℕ
  l' : ℕ
  r' : ℕ
  left : List ℕ
  right : List ℕ
  state : NatState
  cost : ℕ
  time : 1+cost ≤ m.budget+7
  actual : BEval m.R (pick m.compare) s cost state
  fits : Layout m l' r' (q+1) left right
  ready : Ready m l' r' (q+1) left right state
  advance : count left right+1=count xs ys
  endpoints : l'+left.length=l+xs.length ∧ r'+right.length=r+ys.length
  merge : m.merge xs ys=word::m.merge left right
  witness : state.mem q=word
  ineq : state.input=s.input
  outeq : state.output=s.output
  frame : Frame m q 1 s state

private theorem finishLeft (m : Model) (l r q x : ℕ) (xs ys : List ℕ) (s u : NatState) (n : ℕ)
    (stable : Stable m) (layout : Layout m l r q (x::xs) ys) (st : Ready m l r q (x::xs) ys u)
    (time : 1+n ≤ m.budget+7) (body : ∀d,BEval m.R (takeOne 60) u 3 d → BEval m.R (pick m.compare) s n d)
    (merge : m.merge (x::xs) ys=x::m.merge xs ys) (ui : u.input=s.input) (uo : u.output=s.output)
    (uf : ∀j,m.held j → u.mem j=s.mem j) : Nonempty (Changed m l r q (x::xs) ys s) := by
  obtain ⟨d,run,ready,xv,di,doo,frame⟩:=emitFirst m false l r q x xs ys u stable layout st
  refine ⟨⟨x,l+1,r,xs,ys,d,n,time,body d run,moveLayout m l r q x xs ys layout,ready,?_,?_,merge,xv,
    di.trans ui,doo.trans uo,fun j held lo work out=>(frame j held lo work out).trans (uf j held)⟩⟩
  · simp [count];omega
  · simp;omega

private theorem finishRight (m : Model) (l r q y : ℕ) (xs ys : List ℕ) (s u : NatState) (n : ℕ)
    (stable : Stable m) (layout : Layout m l r q xs (y::ys)) (st : Ready m l r q xs (y::ys) u)
    (time : 1+n ≤ m.budget+7) (body : ∀d,BEval m.R (takeOne 61) u 3 d → BEval m.R (pick m.compare) s n d)
    (merge : m.merge xs (y::ys)=y::m.merge xs ys) (ui : u.input=s.input) (uo : u.output=s.output)
    (uf : ∀j,m.held j → u.mem j=s.mem j) : Nonempty (Changed m l r q xs (y::ys) s) := by
  have ss : Live true m r l q (y::ys) xs u := by
    obtain ⟨ok,g,rl,rr,le,re,out,L,Y⟩:=st
    exact ⟨ok,g,rr,rl,re,le,out,Y,L⟩
  have reverse := swapLayout _ _ _ _ _ _ layout
  obtain ⟨d,run,ready,yv,di,doo,frame⟩:=emitFirst m true r l q y ys xs u stable reverse ss
  have next : Ready m l (r+1) (q+1) xs ys d := by
    obtain ⟨ok,g,rr,rl,re,le,out,Y,L⟩:=ready
    exact ⟨ok,g,rl,rr,le,re,out,L,Y⟩
  refine ⟨⟨y,l,r+1,xs,ys,d,n,time,body d run,swapLayout _ _ _ _ _ _ (moveLayout m r l q y ys xs reverse),next,?_,?_,merge,yv,
    di.trans ui,doo.trans uo,fun j held lo work out=>(frame j held lo work out).trans (uf j held)⟩⟩
  · simp [count,Nat.add_assoc]
  · simp;omega

private theorem mergeStep (m : Model) (l r q : ℕ) (xs ys : List ℕ) (s : NatState)
    (stable : Stable m) (oracle : Oracle m) (layout : Layout m l r q xs ys) (st : Ready m l r q xs ys s)
    (live : 0 < count xs ys) : Nonempty (Changed m l r q xs ys s) := by
  have ready := st
  have fit := layout
  obtain ⟨glo,gR,ll,rl,ql,lR,rR,qR,small,_,_,_⟩:=fit
  obtain ⟨ok,g,r60,r61,r62,r63,out,L,Y⟩:=st
  have a : (reg 60).small m.R s.mem ∧ (reg 62).small m.R s.mem := ⟨atReg s (by decide) (by omega) r60,atReg s (by decide) lR r62⟩
  have b : (reg 61).small m.R s.mem ∧ (reg 63).small m.R s.mem := ⟨atReg s (by decide) (by omega) r61,atReg s (by decide) rR r63⟩
  cases xs with
  | nil =>
    cases ys with
    | nil => simp [count] at live
    | cons y ys =>
      have stop : (reg 62).eval s.mem ≤ (reg 60).eval s.mem := by change s.mem 62 ≤ s.mem 60;rw [r62,r60];simp
      exact finishRight m l r q y [] ys s s 4 stable layout ready (by omega) (fun d body=>.no a stop body)
        (by simp [Model.merge]) rfl rfl (fun _ _=>rfl)
  | cons x xs =>
    have left : (reg 60).eval s.mem < (reg 62).eval s.mem := by change s.mem 60 < s.mem 62;rw [r60,r62];simp
    cases ys with
    | nil =>
      have stop : (reg 63).eval s.mem ≤ (reg 61).eval s.mem := by change s.mem 63 ≤ s.mem 61;rw [r63,r61];simp
      exact finishLeft m l r q x xs [] s s 5 stable layout ready (by omega) (fun d body=>.yes a left (.no b stop body))
        (by simp [Model.merge]) rfl rfl (fun _ _=>rfl)
    | cons y ys =>
      have right : (reg 61).eval s.mem < (reg 63).eval s.mem := by change s.mem 61 < s.mem 63;rw [r61,r63];simp
      obtain ⟨n,u,nt,run,valid,bit,ui,uo,frame⟩:=oracle s l r x y ok g r60 r61 ll (by omega) rl (by omega) (headValue L) (headValue Y)
        (small.1 _ (by simp)) (small.2 _ (by simp))
      have uReady := inherit m l r q (x::xs) (y::ys) s u layout ready valid frame
      have kept (j : ℕ) (h : m.held j) : u.mem j=s.mem j := frame j (.inl h)
      by_cases le : m.key x ≤ m.key y
      · have result : u.mem 22=1 := by simpa [le] using bit
        have test : (0:Expr).small m.R u.mem ∧ (reg 22).small m.R u.mem := ⟨by change 0 < m.R;omega,atReg u (by decide) (by omega) result⟩
        have hit : (0:Expr).eval u.mem < (reg 22).eval u.mem := by change 0 < u.mem 22;rw [result];decide
        exact finishLeft m l r q x xs (y::ys) s u (1+(1+(n+(1+3)))) stable layout uReady (by omega)
          (fun d body=>.yes a left (.yes b right (.seq run (.yes test hit body)))) (by simp [Model.merge,le]) ui uo kept
      · have result : u.mem 22=0 := by simpa [le] using bit
        have test : (0:Expr).small m.R u.mem ∧ (reg 22).small m.R u.mem := ⟨by change 0 < m.R;omega,atReg u (by decide) (by omega) result⟩
        have miss : (reg 22).eval u.mem ≤ (0:Expr).eval u.mem := by change u.mem 22 ≤ 0;rw [result]
        exact finishRight m l r q y (x::xs) ys s u (1+(1+(n+(1+3)))) stable layout uReady (by omega)
          (fun d body=>.yes a left (.yes b right (.seq run (.no test miss body)))) (by simp [Model.merge,le]) ui uo kept

private theorem mergeLen (m : Model) (xs ys : List ℕ) : (m.merge xs ys).length=count xs ys := by
  simp [Model.merge,count]

private theorem runMerge (m : Model) (l r q : ℕ) (xs ys : List ℕ) (s : NatState) (stable : Stable m) (oracle : Oracle m)
    (layout : Layout m l r q xs ys) (st : Ready m l r q xs ys s) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 1+(m.budget+7)*count xs ys ∧ BEval m.R (program m.compare) s cost d ∧
      Ready m (l+xs.length) (r+ys.length) (q+count xs ys) [] [] d ∧ wordsAt d.mem q (m.merge xs ys) ∧
      d.input=s.input ∧ d.output=s.output ∧ Frame m q (count xs ys) s d := by
  have fit := layout
  obtain ⟨_,_,_,_,_,hl,hr,_,_,_,_,writable⟩:=fit
  have regs := st
  obtain ⟨_,_,l0,r0,le,re,_,_,_⟩:=regs
  have test : (reg 60+reg 61 : Expr).small m.R s.mem ∧ (reg 62+reg 63 : Expr).small m.R s.mem :=
    ⟨⟨atReg s (by decide) (by omega) l0,atReg s (by decide) (by omega) r0⟩,
     ⟨atReg s (by decide) hl le,atReg s (by decide) hr re⟩⟩
  by_cases live : 0 < count xs ys
  · obtain ⟨move⟩:=mergeStep m l r q xs ys s stable oracle layout st live
    obtain ⟨n,d,nt,run,final,rest,di,doo,frame⟩:=runMerge m move.l' move.r' (q+1) move.left move.right move.state stable oracle move.fits move.ready
    have sizes := move.advance
    have spend := move.time
    have step : (reg 60+reg 61 : Expr).eval s.mem < (reg 62+reg 63 : Expr).eval s.mem := by
      change s.mem 60+s.mem 61 < s.mem 62+s.mem 63
      rw [l0,r0,le,re]
      unfold count at live
      omega
    have cursor : q+1+count move.left move.right=q+count xs ys := by omega
    have ready : Ready m (l+xs.length) (r+ys.length) (q+count xs ys) [] [] d := by
      rwa [move.endpoints.1,move.endpoints.2,cursor] at final
    have outq := writable q le_rfl (by omega)
    have firstRecord : d.mem q=move.word :=
      (frame q outq.1 (by have h:=layout.2.2.2.2.1;omega) outq.2.1 (.inl (by omega))).trans move.witness
    have output : wordsAt d.mem q (m.merge xs ys) := by
      rw [move.merge]
      intro i hi
      cases i with
      | zero => simpa using firstRecord
      | succ i =>
        have h : i < (m.merge move.left move.right).length := by simp at hi;omega
        rw [getElem!_pos (move.word::m.merge move.left move.right) _ hi,List.getElem_cons_succ]
        have v := rest i h
        rw [getElem!_pos (m.merge move.left move.right) i h] at v
        simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using v
    refine ⟨1+move.cost+n,d,?_,.more test step move.actual run,ready,output,di.trans move.ineq,doo.trans move.outeq,?_⟩
    · rw [←sizes,Nat.mul_add,Nat.mul_one];omega
    · intro j held lo work out
      have before : outside q 1 j := out.elim Or.inl (fun h=>.inr (by omega))
      have later : outside (q+1) (count move.left move.right) j := out.elim (fun h=>.inl (by omega)) (fun h=>.inr (by omega))
      exact (frame j held lo work later).trans (move.frame j held lo work before)
  · have eq : count xs ys=0 := by omega
    have zs : xs=[] ∧ ys=[] := by simpa [count,Nat.add_eq_zero_iff] using eq
    obtain ⟨rfl,rfl⟩:=zs
    have stop : (reg 62+reg 63 : Expr).eval s.mem ≤ (reg 60+reg 61 : Expr).eval s.mem := by
      change s.mem 62+s.mem 63 ≤ s.mem 60+s.mem 61;rw [le,re,l0,r0];simp
    exact ⟨1,s,by omega,.stop test stop,by simpa [count] using st,by simp [Model.merge,wordsAt],rfl,rfl,fun _ _ _ _ _=>rfl⟩
termination_by count xs ys
decreasing_by have z := move.advance; omega

theorem solution : NativeMergeCatalog.Spec := by
  refine ⟨runMerge,?_⟩
  intro cmp room
  have cell (r : ℕ) (lo : r < 64) : (takeOne r).room := by
    dsimp [takeOne,dest,NativeRopePrefix.value,NativeRopePrefix.put,NativeRopePrefix.slot,cmds,incr,Cmd.room,Expr.need]
    norm_num [lo]
  dsimp only [NativeMergeCatalog.program,pick,Cmd.room,Expr.need]
  repeat' first | exact room | exact cell _ (by decide) | apply And.intro | decide

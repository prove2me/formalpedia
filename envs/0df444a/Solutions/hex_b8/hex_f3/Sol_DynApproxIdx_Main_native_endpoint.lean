-- Prove2me | solution 1 for DynApproxIdx.Main.native_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:46:08.423129+00:00
-- url     : https://prove2.me/submissions/6f31835a-2c5c-42dd-97ed-a2cc2d454f30

import Definitions.hex_92.hex_26.Def_DynApproxIdx_Main_NativeFragmentEndpoint
open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeFragmentEndpoint

open DynApproxIdx.Main.NativeParseInfo (Summary stored Bounds)
open DynApproxIdx.Main.NativeContextRead (SemanticContextReadSpec numeric accumulator optionalSummary slice)
open DynApproxIdx.Main.NativeContextRead (treeAt word)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.SignatureArena (Bin pointer cell)
open DynApproxIdx.Main.NativeParseInfo (kind)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private def Frame (q : ℕ) (s t : NatState) :=
  t.input=s.input ∧ t.output=s.output ∧
    ∀ j, j ∉ scratch → (j<q+10 ∨ q+19≤j) → t.mem j=s.mem j

private theorem Frame.trans {q : ℕ} {s t u : NatState} (h : Frame q s t) (g : Frame q t u) :
    Frame q s u :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,fun j a b => (g.2.2 j a b).trans (h.2.2 j a b)⟩

private theorem Frame.heap {q : ℕ} {s t : NatState} (h : Frame q s t) {i : ℕ}
    (a : 128 ≤ i) (b : i < q) : t.mem i = s.mem i := by
  apply h.2.2 i _ (.inl (by omega))
  simp [scratch,
    NativeFragmentEndpoint.scratch,NativeContextRead.scratch]
  omega

private theorem tree_frame {R C q : ℕ} {s t : NatState} {f : Bin → NativeParseInfo.Summary}
    {p : ℕ} {a : Bin} (frame : Frame q s t) (old : treeAt R C q f s.mem p a) :
    treeAt R C q f t.mem p a := by
  induction a generalizing p with
  | tip =>
    rw [treeAt] at old ⊢
    obtain ⟨lo,hi,blo,bhi,st,rest⟩ := old
    refine ⟨lo,hi,blo,bhi,?_,rest⟩
    intro i bound
    have le : i < 9 := bound
    rw [frame.heap (by omega) (by omega)]
    exact st i bound
  | fork _ a b l r =>
    rw [treeAt] at old ⊢
    obtain ⟨lo,hi,blo,bhi,st,ct,sz,al,ar⟩ := old
    refine ⟨lo,hi,blo,bhi,?_,ct,sz,?_,?_⟩
    · intro i bound
      have le : i < 9 := bound
      rw [frame.heap (by omega) (by omega)]
      exact st i bound
    · rw [frame.heap (by omega) (by omega)]
      exact l al
    · rw [frame.heap (by omega) (by omega)]
      exact r ar

private theorem Frame.put {q : ℕ} {s : NatState} {i : ℕ} (v : ℕ) (hi : i ∈ scratch) :
    Frame q s (s.put i v) := by
  refine ⟨rfl,rfl,?_⟩
  intro j hj _
  exact Function.update_of_ne (show j ≠ i from fun h => hj (h.symm ▸ hi)) _ _


private theorem Frame.front {R C q p : ℕ} {s t : NatState} {op decode name tree}
    (f : Frame q s t) (h : Frontier R C q op decode name s.mem p tree) :
    Frontier R C q op decode name t.mem p tree := by
  cases tree with
  | none => trivial
  | some _ => exact ⟨tree_frame f h.1,h.2⟩

private theorem subE (a b : Expr) : a-b = Expr.bin .sub a b := rfl
private theorem mulE (a b : Expr) : a*b = Expr.bin .mul a b := rfl
private theorem subN (a b : ℕ) : Nat.sub a b = a-b := rfl
private theorem mulN (a b : ℕ) : Nat.mul a b = a*b := rfl
private theorem minN (a b : ℕ) : Nat.min a b = min a b := rfl


private theorem Frame.fixed {q : ℕ} {s t : NatState} (f : Frame q s t) (hq : 128≤q)
    (i : ℕ) (hi : i=36 ∨ i=37 ∨ i=44 ∨ i=45 ∨ i=46) : t.mem i=s.mem i := by
  apply f.2.2 i _ (.inl (by omega))
  simp [scratch,NativeContextRead.scratch]
  omega

private theorem invoke_exec (context : SemanticContextReadSpec) {q R C p n : ℕ} {s : NatState}
    {op decode name} {t : Bin} (rev : Bool) (amount : Expr)
    (hq : 128≤q) (hr : q+19<R) (hn : n<R)
    (plane : s.mem 36=C) (temp : s.mem 37=q) (root : s.mem 44=p)
    (front : Frontier R C q op decode name s.mem p (some t))
    (small : amount.small R (s.put 38 p).mem) (ev : amount.eval (s.put 38 p).mem=n) :
    ∃ i d, i ≤ 48*(NativeContextRead.height t+1)+4 ∧ BEval R (invoke (kind op) rev amount) s i d ∧
      Frame q s d ∧ accumulator R q d.mem (d.mem 40) (optionalSummary op name (slice rev (word decode t) n)) ∧
      d.mem 47=s.mem 47 ∧ d.mem 48=s.mem 48 := by
  let u := ((s.put 38 p).put 39 n).put 40 0
  have fp : p<R := by
    have tree := front.1
    cases t <;> rw [treeAt] at tree <;> have := tree.2.1 <;> omega
  have fst : BEval R (.set 38 (reg 44)) s 1 (s.put 38 p) := by
    rw [←root]; exact Executes.set ⟨.inl (by decide),by omega⟩
  have snd : BEval R (.set 39 amount) (s.put 38 p) 1 ((s.put 38 p).put 39 n) := by
    rw [← ev]; exact Executes.set small
  have fu : Frame q s u := by
    refine Frame.trans ?_ (Frame.put _ (by simp [scratch,NativeContextRead.scratch]))
    refine Frame.trans ?_ (Frame.put _ (by simp [scratch,NativeContextRead.scratch]))
    exact Frame.put _ (by simp [scratch,NativeContextRead.scratch])
  obtain ⟨i,d,hi,e,inp,out,_,acc,fr⟩ := context op rev R C q p n decode name t u hq hr hn plane temp rfl rfl rfl
    (fu.front front).1 front.2
  have frame : Frame q u d :=
    ⟨inp,out,fun j h => fr j (fun e => h (Finset.mem_union_left _ e))⟩
  refine ⟨1+(1+(1+i)),d,by omega,?_,fu.trans frame,acc,?_,?_⟩
  · refine Executes.seq fst (.seq snd (.seq (.set ?_) e))
    change 0<R; omega
  · exact fr 47 (by simp [NativeContextRead.scratch]) (.inl (by omega))
  · exact fr 48 (by simp [NativeContextRead.scratch]) (.inl (by omega))

private theorem load_small {R p : ℕ} {s : NatState} (pos : 128≤p) (room : p+19<R)
    (hp : s.mem 40=p) {n : ℕ} (hn : n≤18) (v : s.mem (p+n) < R) :
    (cell 40 n).small R s.mem := by
  simp [cell,pointer,Expr.small,Expr.eval,Op.nat,Outside,hp,v] <;> omega

private theorem do_block {q R : ℕ} {s : NatState} {a b : Expr}
    (aa : a.small R s.mem) (bb : b.small R (s.put 47 (a.eval s.mem)).mem) :
    ∃ t, BEval R (block 47 a 48 b) s 2 t ∧ Frame q s t ∧
      t.mem 47=a.eval s.mem ∧ t.mem 48=b.eval (s.put 47 (a.eval s.mem)).mem :=
  ⟨_,Executes.seq (.set aa) (.set bb),
   Frame.trans (Frame.put _ (by simp [scratch])) (Frame.put _ (by simp [scratch])),rfl,rfl⟩

private theorem read_one {q R p : ℕ} {s : NatState}
    (pos : 128≤p) (room : p+19<R) (hp : s.mem 40=p)
    (i j : ℕ) (hi : i≤18) (hj : j≤18) (vi : s.mem (p+i)<R) (vj : s.mem (p+j)<R) :
    ∃ t, BEval R (block 47 (cell 40 i) 48 (cell 40 j)) s 2 t ∧ Frame q s t ∧
      t.mem 47=s.mem (p+i) ∧ t.mem 48=s.mem (p+j) := by
  have h (v : ℕ) : (s.put 47 v).mem (p+j) = s.mem (p+j) :=
    Function.update_of_ne (by omega) _ _
  obtain ⟨t,et,ft,x,y⟩ := do_block (q:=q) (b:=cell 40 j) (load_small pos room hp hi vi)
    (load_small pos room (show (s.put 47 _).mem 40=p from hp) hj (by rw [h];exact vj))
  refine ⟨t,et,ft,?_,?_⟩
  · simpa [cell,pointer,Expr.eval,Op.nat,hp] using x
  · rw [y]
    change (s.put 47 _).mem (s.mem 40+j)=_
    rw [hp,h]

private theorem edge_block {q R p : ℕ} {s : NatState}
    (pos : 128≤p) (room : p+19<R) (hp : s.mem 40=p)
    (i : ℕ) (hi : i≤18) (vi : s.mem (p+i)<R) :
    ∃ t, BEval R (block 47 (cell 40 i) 48 1) s 2 t ∧ Frame q s t ∧
      t.mem 47=s.mem (p+i) ∧ t.mem 48=1 := by
  obtain ⟨t,et,ft,x,y⟩ := do_block (q:=q) (b:=1) (load_small pos room hp hi vi)
    (by change 1<R;omega)
  exact ⟨t,et,ft,by simpa [cell,pointer,Expr.eval,Op.nat,hp] using x,y⟩

private theorem zero_block {q R : ℕ} {s : NatState} (hr : 0<R) :
    ∃ t, BEval R (block 47 0 48 0) s 2 t ∧ Frame q s t ∧ t.mem 47=0 ∧ t.mem 48=0 :=
  do_block (a:=0) (b:=0) hr hr

private theorem initial_eq (x : ParseSymbol) (xs : List ParseSymbol) :
    (takeInitial x xs).1 = (xs.takeWhile (fun y => decide (some y = some x))).length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases e : x=y
    · subst y; simp [takeInitial,ih]
    · simp [takeInitial,e,Ne.symm e]

private theorem run_eq (x : ParseSymbol) (xs : List ParseSymbol) :
    MeasuredParseEndpoints.runPrefix (x::xs) = (takeInitial x xs).1+1 := by
  simp [MeasuredParseEndpoints.runPrefix, initial_eq]

private theorem run_fit (x : ParseSymbol) (xs : List ParseSymbol) :
    MeasuredParseEndpoints.runPrefix (x::xs) ≤ (x::xs).length :=
  by
    unfold MeasuredParseEndpoints.runPrefix
    apply List.Sublist.length_le
    exact List.takeWhile_sublist _

private theorem cut_result {q R : ℕ} {s : NatState} {name op xs}
    (hr : 0<R) (acc : accumulator R q s.mem (s.mem 40) (optionalSummary op name xs))
    (len : (op.apply xs).length<R) :
    ∃ t, BEval R (.ifLt 0 (reg 40) (.set 49 (cell 40 12)) (.set 49 0)) s 2 t ∧
      Frame q s t ∧ t.mem 49=(op.apply xs).length ∧ t.mem 47=s.mem 47 ∧ t.mem 48=s.mem 48 := by
  by_cases empty : xs=[]
  · subst xs
    have e : s.mem 40=0 := acc
    refine ⟨_,Executes.no ?_ ?_ (.set ?_),Frame.put _ (by simp [scratch]),?_,rfl,rfl⟩
    · simp [Expr.small,Outside,e,hr]
    · exact le_of_eq e
    · exact hr
    · cases op <;> rfl
  · rw [optionalSummary,if_neg empty,accumulator] at acc
    obtain ⟨pos,room,st,_⟩ := acc
    have v : s.mem (s.mem 40+12)=(op.apply xs).length := st 2 (by change 2<9;decide)
    have sm := load_small pos room rfl (show 12≤18 by decide) (v.symm ▸ len)
    refine ⟨_,Executes.yes ?_ ?_ (.set sm),Frame.put _ (by simp [scratch]),v,rfl,rfl⟩
    · simp [Expr.small,Outside];omega
    · change 0<s.mem 40;omega

private theorem read_edge {q R : ℕ} {s : NatState} {name op xs} (rev : Bool)
    (hr : 1<R) (acc : accumulator R q s.mem (s.mem 40) (optionalSummary op name xs))
    (len : xs.length<R) (names : ∀ x∈xs,name x+1<R) :
    ∃ n t, n≤4 ∧ BEval R (readEdge (kind op) rev) s n t ∧ Frame q s t ∧
      (t.mem 47,t.mem 48)=nameWord name (clipFragmentEnd op rev (if rev then xs.reverse else xs)).1 := by
  unfold readEdge
  by_cases empty : xs=[]
  · subst xs
    have e : s.mem 40=0 := acc
    obtain ⟨t,et,ft,x,y⟩ := zero_block (q:=q) (s:=s) (show 0<R by omega)
    refine ⟨3,t,by decide,Executes.no ?_ (by change s.mem 40≤0;omega) et,ft,?_⟩
    · simp [Expr.small,Outside,e];omega
    · simp [x,y,clipFragmentEnd,nameWord]
  rw [optionalSummary,if_neg empty,accumulator] at acc
  obtain ⟨pos,room,st,_⟩ := acc
  have b : (0:Expr).small R s.mem ∧ (reg 40).small R s.mem := by
    simp [Expr.small,Outside];omega
  have p : (0:Expr).eval s.mem < (reg 40).eval s.mem := by change 0<s.mem 40;omega
  cases rev with
  | false =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have id : s.mem (s.mem 40+13)=name x+1 := st 3 (by change 3<9;decide)
      have fit := names x (by simp)
      cases op with
      | runs =>
        have count : s.mem (s.mem 40+15)=MeasuredParseEndpoints.runPrefix (x::xs) := st 5 (by change 5<9;decide)
        obtain ⟨t,e,f,a,c⟩ := read_one (q:=q) pos room rfl 13 15 (by decide) (by decide) (id.symm ▸ fit)
          (by rw [count]; exact lt_of_le_of_lt (run_fit x xs) len)
        exact ⟨3,t,by decide,Executes.yes b p e,f,Prod.ext (a.trans id) (c.trans (count.trans (run_eq x xs)))⟩
      | half L =>
        have flag : s.mem (s.mem 40+17)=if x∈L then 1 else 0 := st 7 (by change 7<9;decide)
        have check := load_small pos room rfl (show 17≤18 by decide) (by rw [flag];split <;> omega)
        by_cases hit : x∈L
        · rw [if_pos hit] at flag
          obtain ⟨t,e,f,a,c⟩ := zero_block (q:=q) (s:=s) (show 0<R by omega)
          refine ⟨4,t,by decide,Executes.yes b p (.no ⟨check,hr⟩ (by change 1 ≤ s.mem (s.mem 40+17);omega) e),f,?_⟩
          simp [a,c,clipFragmentEnd,nameWord,hit]
        · rw [if_neg hit] at flag
          obtain ⟨t,e,f,a,c⟩ := edge_block (q:=q) pos room rfl 13 (by decide) (id.symm ▸ fit)
          refine ⟨4,t,by decide,Executes.yes b p (.yes ⟨check,hr⟩ ?_ e),f,?_⟩
          · change s.mem (s.mem 40+17)<1;omega
          · simp [a,c,id,clipFragmentEnd,nameWord,hit]
  | true =>
    induction xs using List.reverseRecOn with
    | nil => contradiction
    | append_singleton xs x _ =>
      have id : s.mem (s.mem 40+14)=name x+1 := by
        have h := st 4 (by change 4<9;decide)
        simpa [numeric,NativeParseInfo.encode,MeasuredParseEndpoints.info,Summary.words] using h
      have fit := names x (by simp)
      cases op with
      | runs =>
        have count : s.mem (s.mem 40+16)=MeasuredParseEndpoints.runPrefix (x::xs.reverse) := by
          have h := st 6 (by change 6<9;decide)
          simpa [numeric,NativeParseInfo.encode,MeasuredParseEndpoints.info,Summary.words] using h
        obtain ⟨t,e,f,a,c⟩ := read_one (q:=q) pos room rfl 14 16 (by decide) (by decide) (id.symm ▸ fit)
          (by rw [count]; apply lt_of_le_of_lt (run_fit x xs.reverse);simpa using len)
        refine ⟨3,t,by decide,Executes.yes b p e,f,?_⟩
        simp [a,c,id,count,clipFragmentEnd,nameWord,run_eq]
      | half L =>
        have flag : s.mem (s.mem 40+18)=if x∈L then 1 else 0 := by
          have h := st 8 (by change 8<9;decide)
          simpa [numeric,NativeParseInfo.encode,MeasuredParseEndpoints.info,Summary.words,NativeParseInfo.flag] using h
        have check := load_small pos room rfl (show 18≤18 by decide) (by rw [flag];split <;> omega)
        by_cases hit : x∈L
        · rw [if_pos hit] at flag
          obtain ⟨t,e,f,a,c⟩ := edge_block (q:=q) pos room rfl 14 (by decide) (id.symm ▸ fit)
          refine ⟨4,t,by decide,Executes.yes b p (.yes ⟨show 0<R by omega,check⟩ ?_ e),f,?_⟩
          · change 0<s.mem (s.mem 40+18);omega
          · simp [a,c,id,clipFragmentEnd,nameWord,hit]
        · rw [if_neg hit] at flag
          obtain ⟨t,e,f,a,c⟩ := zero_block (q:=q) (s:=s) (show 0<R by omega)
          refine ⟨4,t,by decide,Executes.yes b p (.no ⟨show 0<R by omega,check⟩ (by change s.mem (s.mem 40+18) ≤ 0;omega) e),f,?_⟩
          simp [a,c,clipFragmentEnd,nameWord,hit]
private theorem apply_len (op : FragmentPass) (xs : List ParseSymbol) :
    (op.apply xs).length ≤ xs.length := by
  cases op with
  | runs =>
    simp only [FragmentPass.apply,runLevel,List.length_map]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [parseRuns]
      cases e : parseRuns xs with
      | nil => simp
      | cons z zs =>
        rw [e] at ih
        rcases z with ⟨y,n⟩
        by_cases he : x=y <;> simp [he] at * <;> omega
  | half L =>
    simp only [FragmentPass.apply]
    induction xs using halfLevel.induct L with
    | case1 => rfl
    | case2 => exact le_rfl
    | case3 x y xs h ih => rw [halfLevel,if_pos h]; simp; omega
    | case4 x y xs h ih => rw [halfLevel,if_neg h]; simpa using ih

private theorem initial (x : ParseSymbol) (xs : List ParseSymbol) :
    List.replicate (takeInitial x xs).1 x ++ (takeInitial x xs).2 = xs := by
  induction xs with
  | nil => simp [takeInitial]
  | cons y ys ih =>
    by_cases e : x=y
    · subst y; simp [takeInitial,List.replicate_succ,ih]
    · simp [takeInitial,e]

private theorem end_cut (op : FragmentPass) (rev : Bool) (xs : List ParseSymbol) :
    rowTokens (clipFragmentEnd op rev xs).1 ++ (clipFragmentEnd op rev xs).2 = xs := by
  cases xs with
  | nil => simp [clipFragmentEnd,rowTokens]
  | cons x xs =>
    cases op with
    | runs => simp [clipFragmentEnd,rowTokens,List.replicate_succ,initial]
    | half L => cases rev <;> by_cases e : x ∈ L <;> simp [clipFragmentEnd,rowTokens,e]

private theorem arity (name : ParseSymbol → ℕ) (row : Option FragmentRow) :
    (nameWord name row).2 = (rowTokens row).length := by
  cases row <;> simp [rowTokens,nameWord]

private theorem hold_bound (op : FragmentPass) (rev : Bool) (xs : List ParseSymbol) :
    fragmentHold op rev xs ≤ xs.length := by
  have h := congrArg List.length (end_cut op rev xs)
  rw [List.length_append] at h
  exact le_trans (Nat.le_add_right _ _) h.le

private theorem plusE (a b : Expr) : a+b = Expr.bin .add a b := rfl
private theorem plusN (a b : ℕ) : Nat.add a b = a+b := rfl

private theorem main_exec (context : SemanticContextReadSpec) {q R C p i : ℕ} {s : NatState}
    {op decode name} {t : Bin} (rev : Bool)
    (hq : 128≤q) (hr : q+19<R) (hi : i ≤ (word decode t).length)
    (plane : s.mem 36=C) (temp : s.mem 37=q) (root : s.mem 44=p)
    (left : s.mem 45=i) (len : s.mem 46=(word decode t).length)
    (front : Frontier R C q op decode name s.mem p (some t)) :
    let xs := word decode t
    let out := nameWord name (descriptor rev op xs i)
    ∃ n d, n ≤ 96*(NativeContextRead.height t+1)+19 ∧ BEval R (program (kind op) rev) s n d ∧
      d.mem 47=out.1 ∧ d.mem 48=out.2 ∧ d.mem 49=cut rev op xs i ∧ Frame q s d := by
  intro xs out
  have size : xs.length<R := front.2.count
  have ih : i≤xs.length := hi
  let n := if rev then i else xs.length-i
  have xn : n<R := by unfold n;split <;> omega
  have e1 : (if rev then reg 45 else reg 46-reg 45).small R (s.put 38 p).mem := by
    cases rev <;> simp [Expr.small,Outside,NatState.put,subE,left,len] <;> unfold xs at * <;> omega
  have e2 : (if rev then reg 45 else reg 46-reg 45).eval (s.put 38 p).mem=n := by
    cases rev <;> simp [Expr.eval,NatState.put,subE,left,len,Op.nat,subN,n,xs]
  obtain ⟨k,a,ka,ea,fa,acc,_⟩ := invoke_exec context (!rev) _ hq hr xn plane temp root front e1 e2
  let ys := if rev then xs.take i else xs.drop i
  have eq : slice (!rev) (word decode t) n = ys := by
    cases rev <;> simp [slice,n,ys,xs,Nat.sub_sub_self hi]
  rw [eq] at acc
  have syl : ys.length<R := by unfold ys;split <;> simp only [List.length_take,List.length_drop] <;> omega
  have nms : ∀ z∈ys,name z+1<R := by
    intro z hz
    apply front.2.names
    unfold ys at hz
    split at hz
    · exact List.mem_of_mem_take hz
    · exact List.mem_of_mem_drop hz
  obtain ⟨j,b,jb,eb,fb,edges⟩ := read_edge rev (by omega) acc syl nms
  have result : (b.mem 47,b.mem 48)=out := by cases rev <;> simpa [ys,descriptor,out] using edges
  have a47 : b.mem 47=out.1 := congrArg Prod.fst result
  have a48 : b.mem 48=out.2 := congrArg Prod.snd result
  have h48 : b.mem 48=fragmentHold op rev (if rev then ys.reverse else ys) := by
    rw [a48]
    unfold out descriptor
    cases rev <;> simp [arity,fragmentHold,ys]
  have bound := hold_bound op rev (if rev then ys.reverse else ys)
  have small : b.mem 48<R := by rw [h48];apply lt_of_le_of_lt bound;split <;> simpa using syl
  let m := if rev then i-b.mem 48 else i+b.mem 48
  have ml : m<R := by
    unfold m
    cases rev <;> simp [ys] at bound h48 ⊢ <;> omega
  have frame := fa.trans fb
  have loc := (frame.fixed hq 45 (by omega)).trans left
  have f1 : (if rev then reg 45-reg 48 else reg 45+reg 48).small R (b.put 38 p).mem := by
    cases rev <;> simp [Expr.small,Outside,NatState.put,subE,plusE,loc] <;> omega
  have f2 : (if rev then reg 45-reg 48 else reg 45+reg 48).eval (b.put 38 p).mem=m := by
    cases rev <;> simp [Expr.eval,NatState.put,subE,plusE,loc,Op.nat,subN,plusN,m]
  obtain ⟨w,c,wc,ec,fc,acc',c47,c48⟩ := invoke_exec context false _ hq hr ml
    ((frame.fixed hq 36 (by omega)).trans plane) ((frame.fixed hq 37 (by omega)).trans temp)
    ((frame.fixed hq 44 (by omega)).trans root) (frame.front front) f1 f2
  have low : (op.apply (slice false (word decode t) m)).length<R := by
    apply lt_of_le_of_lt (apply_len _ _)
    change (xs.take m).length<R
    rw [List.length_take];omega
  obtain ⟨d,ed,fd,d49,d47,d48⟩ := cut_result (by omega) acc' low
  refine ⟨k+(j+(w+2)),d,by omega, Executes.seq ea (.seq eb (.seq ec ed)),
    d47.trans (c47.trans a47),d48.trans (c48.trans a48),?_,frame.trans (fc.trans fd)⟩
  rw [d49]
  cases rev <;> simp [slice,m,h48,ys,cut,lookupLeftCut,lookupRightCut,xs]

private theorem context_room : ∀ mode rev, (NativeContextRead.program mode rev).room := by
  intro mode rev
  cases mode <;> cases rev <;>
    simp only [NativeContextRead.program, NativeContextRead.step, NativeContextRead.absorb,
      NativeParseInfo.parentCmd,NativeParseInfo.parentFields,NativeParseInfo.loadRegisters,
      NativeParseInfo.credit,NativeParseInfo.discount,NativeParseInfo.extendLeading,
      NativeParseInfo.extendTrailing,NativeParseInfo.whenEq,NativeParseInfo.install,
      NativeParseInfo.outputFields,SignatureArena.emitFields,Cmd.room] <;> repeat' first | apply And.intro | decide

theorem solution (context : SemanticContextReadSpec)
    : NativeEndpointSpec := by
  have room := context_room
  constructor
  · intro op rev R C q p i decode name tree s xs cmd out hq hr hi plane temp root left len front
    have size : xs.length<R := by
      unfold xs
      cases tree with
      | none => change 0<R;omega
      | some t => exact front.2.count
    have check : (0:Expr).small R s.mem ∧ (reg 46).small R s.mem := by
      simp [Expr.small,Outside,len,size];omega
    by_cases e : xs=[]
    · have zero : s.mem 46=0 := by rw [len,e];rfl
      obtain ⟨t,et,ft,a,b⟩ := zero_block (q:=q) (s:=s) (show 0<R by omega)
      refine ⟨4,_,by omega,Executes.no check ?_ (.seq et (.set ?_)),?_,?_,?_,ft.trans (Frame.put _ (by simp [scratch]))⟩
      · change s.mem 46 ≤ 0; omega
      · change 0<R; omega
      · cases rev <;> simp [NatState.put,a,out,descriptor,e,clipFragmentEnd,nameWord]
      · cases rev <;> simp [NatState.put,b,out,descriptor,e,clipFragmentEnd,nameWord]
      · rw [e]
        cases rev <;> cases op <;> simp [NatState.put,cut,lookupLeftCut,lookupRightCut,FragmentPass.apply,runLevel,parseRuns,halfLevel] <;> rfl
    · have pos : 0<s.mem 46 := by rw [len]; exact List.length_pos_of_ne_nil e
      unfold xs at *
      cases tree with
      | none => exact False.elim (e rfl)
      | some t =>
        obtain ⟨i,d,cost,ev,result⟩ := main_exec context rev hq hr hi plane temp root left len front
        refine ⟨1+i,d,?_,Executes.yes check pos ev,result⟩
        change 1+i ≤ 96*(NativeContextRead.height t+1)+20
        omega
  · intro mode rev
    have invoke_room (rev' : Bool) (a : Expr) (fit : 64+a.need ≤ 128) : (invoke mode rev' a).room :=
      ⟨⟨by decide,by decide⟩,⟨by decide,fit⟩,⟨by decide,by decide⟩,room mode rev'⟩
    unfold withEmpty program
    refine ⟨?_,⟨invoke_room _ _ ?_,?_,invoke_room _ _ ?_,?_⟩,?_⟩
    all_goals cases mode <;> cases rev <;> simp [readEdge,setEdge,block,Cmd.room,Expr.need,cell,pointer,subE,plusE] <;> decide

-- Prove2me | solution 1 for DynApproxIdx.Main.native_assemble_clipped_substring_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T15:20:53.865463+00:00
-- url     : https://prove2.me/submissions/0cadf51f-9303-493a-8886-f88e129dda30

import Definitions.hex_b7.hex_e1.Def_DynApproxIdx_Main_NativeAnchorFringeAssembly
import Theorems.hex_08.hex_45.Thm_DynApproxIdx_Main_native_slice_persistent_anchor_rows
import Theorems.hex_0d.hex_24.Thm_DynApproxIdx_Main_indexed_two_fringe_substring
import Theorems.hex_ee.hex_4b.Thm_DynApproxIdx_Main_native_measured_anchor_allocation
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.MeasuredAnchorArena
open DynApproxIdx.Main.NativeAnchorRowSplit
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
open DynApproxIdx.Main.NativeAnchorFringeAssembly
private theorem joinFlat (a b : Part) : flat (join a b)=flat a++flat b := by cases a <;> cases b <;>simp [join,flat,contents]
private theorem joinTall (axis : Axis) (a b : Part) : tally axis (join a b)=tally axis a+tally axis b := by cases a <;> cases b <;> simp [join,tally,weight]
private theorem joinDepth (a b : Part) : depth (join a b) ≤ 1+max (depth a) (depth b) := by cases a <;>cases b <;>simp [join,depth,height] <;>omega
private def V (R : ℕ) (s : NatState) (x : Expr) (n : ℕ) := x.small R s.mem ∧ x.eval s.mem=n
private theorem regVal {R : ℕ} (s : NatState) (r v : ℕ) (lo:r<64) (bound:v<R) (eq:s.mem r=v) : V R s (reg r) v :=
  ⟨⟨Or.inl lo,eq.trans_lt bound⟩,eq⟩
private theorem litVal {R : ℕ} (s : NatState) (n : ℕ) (lt:n<R) : V R s (.lit n) n := ⟨lt,rfl⟩
private theorem setVal {R r x : ℕ} {s : NatState} {e : Expr} (v : V R s e x) : BEval R (.set r e) s 1 (s.put r x) := by
  obtain ⟨_,rfl⟩:=v;exact .set ‹_›
private theorem keeps {s : NatState} {j v a : ℕ} (h:a≠j) : (s.put j v).mem a=s.mem a := by simp [NatState.put,Function.update_of_ne h]
private def Update (regs : Finset ℕ) (top n : ℕ) (s d : NatState) := (∀j,j∉regs → (j<top ∨ top+n ≤ j) → d.mem j=s.mem j) ∧ d.input=s.input ∧ d.output=s.output
private theorem idle (r : Finset ℕ) (top : ℕ) (s : NatState) : Update r top 0 s s := ⟨fun _ _ _=>rfl,rfl,rfl⟩
private theorem assign (r : Finset ℕ) (top : ℕ) (s : NatState) (j v : ℕ) (mem:j∈r) : Update r top 0 s (s.put j v) :=
  ⟨fun a clear _=>keeps (show a≠j from fun e=>clear (e.symm ▸ mem)),rfl,rfl⟩
private theorem unionUpdate {r top n k s u d} (a : Update r top n s u) (b : Update r (top+n) k u d) :
    Update r top (n+k) s d :=
  ⟨fun j clear far=>(b.1 _ clear (by omega)).trans (a.1 _ clear (by omega)),b.2.1.trans a.2.1,b.2.2.trans a.2.2⟩
private theorem weaker {r r' : Finset ℕ} {top n s d} (h:Update r top n s d) (sub:r⊆r') : Update r' top n s d :=
  ⟨fun j nr far=>h.1 _ (fun h=>nr (sub h)) far,h.2⟩
private theorem movePlaced {R top n p : ℕ} {s d : NatState} {r : Finset ℕ} (sm:∀j∈r,j<64) {t : Tree}
    (heap:placed R top s.mem p t) (f:Update r top n s d) : placed R (top+n) d.mem p t :=
  (native_measured_anchor_allocation R top s).2.1 _ _ _ _ heap (by omega) (fun j hj far=>f.1 _ (fun h=>by have :=sm _ h;omega) (.inl far))
private theorem movePart {R top n p : ℕ} {s d : NatState} {r : Finset ℕ} (sm:∀j∈r,j<64) {t : Part}
    (heap:placedPart R top s.mem p t) (f:Update r top n s d) : placedPart R (top+n) d.mem p t := by
  cases t with
  | none=>exact heap
  | some t=>exact movePlaced sm heap f
private theorem placedBounds {R top p : ℕ} {m : ℕ→ℕ} (t : Tree) (h:placed R top m p t) : 128 ≤ p ∧ p+9 ≤ top := by
  cases t <;>exact ⟨h.1,h.2.1⟩
private theorem boundPtr {R top p : ℕ} {m : ℕ→ℕ} (t : Part) (heap:placedPart R top m p t) (room:0<top) : p<top := by
  cases t with
  | none=>change p=0 at heap;omega
  | some t=>have :=(placedBounds t heap).2;omega
private theorem crossReg {r top n s d} (f:Update r top n s d) (low:128 ≤ top) (j : ℕ) (sm:j<64) (clear:j∉r) :
    d.mem j=s.mem j:=f.1 _ clear (.inl (by omega))
private theorem transferPart {R top n s d r j t} (sm:∀i∈r,i<64) (f:Update r top n s d) (low:128 ≤ top) (jr:j<64) (clear:j∉r)
    (heap:placedPart R top s.mem (s.mem j) t) : placedPart R (top+n) d.mem (d.mem j) t := by
  rw [crossReg f low _ jr clear];exact movePart sm heap f
private theorem regSmall (rev : Bool) : ∀j∈touched rev,j<64:=by cases rev <;>decide
private theorem appendMass (ax : Axis) (l r : List NativeAnchorFringeAssembly.Row) : mass ax (l++r)=mass ax l+mass ax r := by simp [mass,total]
private theorem consMass (ax : Axis) (x : NativeAnchorFringeAssembly.Row) (xs : List NativeAnchorFringeAssembly.Row) : mass ax (x::xs)=weight ax (.leaf (payload x))+mass ax xs := by simp [mass,total]
private theorem reverseMass (ax : Axis) (xs : List NativeAnchorFringeAssembly.Row) : mass ax xs.reverse=mass ax xs := by simp [mass,total,List.map_reverse]
private theorem addMass (ax : Axis) (rev : Bool) (a : Part) (r : NativeAnchorFringeAssembly.Row) :
    tally ax (addRow rev a r)=tally ax a+weight ax (.leaf (payload r)) := by
  cases rev
  · exact joinTall ax a (some (.leaf (payload r)))
  · exact (joinTall ax (some (.leaf (payload r))) a).trans (Nat.add_comm ..)
private theorem flatLeaf (x : Payload) : flat (some (.leaf x))=[x] := rfl
private theorem appendShape (rev : Bool) (a : Part) (xs : List NativeAnchorFringeAssembly.Row) :
    flat (NativeAnchorFringeAssembly.build rev a xs)=(if rev then (xs.reverse.map payload)++flat a else flat a++xs.map payload) ∧
    depth (NativeAnchorFringeAssembly.build rev a xs) ≤ depth a+xs.length := by
  induction xs generalizing a with
  | nil=>simp [NativeAnchorFringeAssembly.build]
  | cons x xs ih=>
    obtain ⟨words,dep⟩:=ih (addRow rev a x)
    change flat (NativeAnchorFringeAssembly.build rev (addRow rev a x) xs)=_ ∧ depth (NativeAnchorFringeAssembly.build rev (addRow rev a x) xs) ≤ _
    constructor
    · cases rev <;>simpa only [addRow,Bool.false_eq_true,if_false,if_true,List.reverse_cons,List.map_append,List.map_singleton,List.map_cons,joinFlat,List.append_assoc,List.singleton_append,flatLeaf,List.map_nil,List.nil_append] using words
    · have h:depth (addRow rev a x) ≤ depth a+1:=by
        cases rev
        · simpa [addRow,depth,height,Nat.add_comm] using joinDepth a (some (.leaf (payload x)))
        · simpa [addRow,depth,height,Nat.add_comm] using joinDepth (some (.leaf (payload x))) a
      simp only [List.length_cons];omega
private theorem adds {R x y : ℕ} {s : NatState} {a b : Expr} (u:V R s a x) (v:V R s b y) : V R s (a+b) (x+y) :=
  ⟨⟨u.1,v.1⟩,congrArg₂ Nat.add u.2 v.2⟩
private theorem subs {R x y : ℕ} {s : NatState} {a b : Expr} (u:V R s a x) (v:V R s b y) : V R s (a-b) (x-y) :=
  ⟨⟨u.1,v.1⟩,congrArg₂ Nat.sub u.2 v.2⟩
private theorem muls {R x y : ℕ} {s : NatState} {a b : Expr} (u:V R s a x) (v:V R s b y) : V R s (a*b) (x*y) :=
  ⟨⟨u.1,v.1⟩,congrArg₂ Nat.mul u.2 v.2⟩
private theorem loadVal {R j x : ℕ} {s : NatState} {e : Expr} (addr : V R s e j) (high : 128 ≤ j) (bound : x<R) (eq : s.mem j=x) : V R s (.load e) x := by
  have v:s.mem (e.eval s.mem)=x:=addr.2 ▸ eq
  exact ⟨⟨addr.1,Or.inr (addr.2 ▸ high),v.trans_lt bound⟩,v⟩
private def ord (rev : Bool) (n i : ℕ) := if rev then n-(i+1) else i
private theorem address {R base n i : ℕ} {s : NatState} (rev : Bool) (hi:base+2*n<R) (lo:128 ≤ base)
    (bound:i<n) (ptr:s.mem 46=base) (len:s.mem 47=n) (counter:s.mem 48=i) : V R s (entry rev) (base+2*ord rev n i) := by
  have vi:=regVal (R:=R) s 48 i (by decide) (by omega) counter
  have vn:=regVal (R:=R) s 47 n (by decide) (by omega) len
  have idx:V R s (NativeAnchorFringeAssembly.index rev) (ord rev n i):=by cases rev
                                                                          · exact vi
                                                                          · exact subs vn (adds vi (litVal _ 1 (by omega)))
  exact adds (regVal _ _ _ (by decide) (by omega) ptr) (muls (litVal _ 2 (by omega)) idx)
private theorem getRow {R top base i : ℕ} {rev : Bool} {a : Part} {rows : List NativeAnchorFringeAssembly.Row} {s : NatState}
    (act:Actual R top base rev a rows s) (room:top<R) (lt:i<rows.length) (cursor:s.mem 48=i) (sizes:∀x∈rows,x.1<R ∧ x.2<R) :
    let j:=ord rev rows.length i
    let row:=rows[j]!
    ∃ d,BEval R (readPayload rev) s 4 d ∧ d.mem 7=row.1*row.2 ∧ d.mem 8=1 ∧ d.mem 9=row.1 ∧ d.mem 10=row.2 ∧
      Update ({7,8,9,10}:Finset ℕ) top 0 s d := by
  intro j row
  obtain ⟨lo,hi,table_,ptr,len,_,_⟩:=act
  have valid:j<rows.length:=by unfold j ord;split <;>omega
  have eq:row=rows[j]:=getElem!_pos rows j valid
  obtain ⟨fst,snd⟩:=table_ j valid
  have dims:=sizes _ (List.getElem_mem valid)
  let t:=s.put 9 row.1
  let u:=t.put 10 row.2
  let v:=u.put 7 (row.1*row.2)
  let d:=v.put 8 1
  have ad:=address rev (hi.trans_lt room) lo lt ptr len cursor
  have x:=loadVal ad (by omega) dims.1 fst
  have at':=address (s:=t) rev (hi.trans_lt room) lo lt ((keeps (by decide : 46≠9)).trans ptr) ((keeps (by decide : 47≠9)).trans len) ((keeps (by decide : 48≠9)).trans cursor)
  have y:=loadVal (adds at' (litVal _ 1 (by omega))) (by omega) dims.2 ((keeps (by omega : base+2*j+1≠9)).trans snd)
  have xv:=regVal (R:=R) u 9 row.1 (by decide) (eq ▸ dims.1) (by simp [u,t,NatState.put])
  have yv:=regVal (R:=R) u 10 row.2 (by decide) (eq ▸ dims.2) (by simp [u,NatState.put])
  rw [←eq] at x y
  let rs:Finset ℕ:={7,8,9,10}
  have st:Update rs top 0 s t:=assign _ _ _ _ _ (by decide)
  have tu:Update rs top 0 t u:=assign _ _ _ _ _ (by decide)
  have uv:Update rs top 0 u v:=assign _ _ _ _ _ (by decide)
  have vd:Update rs top 0 v d:=assign _ _ _ _ _ (by decide)
  exact ⟨d,.seq (setVal x) (.seq (setVal y) (.seq (setVal (muls xv yv)) (.seq (setVal (litVal _ 1 (by omega))) (.skip _)))),
    by simp [d,v,NatState.put],by simp [d,NatState.put],by simp [d,v,u,t,NatState.put],by simp [d,v,u,NatState.put],unionUpdate st (unionUpdate tu (unionUpdate uv vd))⟩
private def packedRegs : Finset ℕ := {6,7,8,9,10,50}
private theorem packedSmall : ∀j∈packedRegs,j<64:=by decide
private theorem newLeaf {R top : ℕ} {s : NatState} (row : NativeAnchorFringeAssembly.Row)
    (lo:128 ≤ top) (hi:top+9<R) (words:row.1<R ∧ row.2<R ∧ row.1*row.2<R) (cursor:s.mem 6=top)
    (letters:s.mem 7=row.1*row.2) (live:s.mem 8=1) (fst:s.mem 9=row.1) (snd:s.mem 10=row.2) :
    ∃ d,BEval R fresh s 11 d ∧ d.mem 6=top+9 ∧ placed R (top+9) d.mem (d.mem 50) (.leaf (payload row)) ∧ Update packedRegs top 9 s d := by
  obtain ⟨t,code,ii,oo,leaf_,keep⟩:=(native_measured_anchor_allocation R top s).2.2.1 (payload row) lo hi cursor letters live fst snd words.2.2 (by change 1<R;omega) words.1 words.2.1
  let u:=t.put 50 top;let d:=u.put 6 (top+9)
  have old:t.mem 6=top:=(keep 6 (.inl (by omega))).trans cursor
  have addr:=regVal (R:=R) t 6 top (by decide) (by omega) old
  have bump:=adds (regVal (R:=R) u 6 top (by decide) (by omega) ((keeps (by decide : 6≠50)).trans old)) (litVal _ 9 (by omega))
  have g:Update packedRegs top 9 s t:=⟨fun i _ h=>keep i h,ii,oo⟩
  have f:Update packedRegs (top+9) 0 t u:=assign _ _ _ _ _ (by decide)
  have w:Update packedRegs (top+9) 0 u d:=assign _ _ _ _ _ (by decide)
  have fw:=unionUpdate f w
  refine ⟨d,.seq code (.seq (setVal addr) (.seq (setVal bump) (.skip _))),by simp [d,NatState.put],?_,unionUpdate g fw⟩
  have eq:d.mem 50=top:=by simp [d,u,NatState.put]
  rw [eq];exact movePlaced (top:=top+9) (n:=0) packedSmall leaf_ fw
private theorem actNext {R base top n : ℕ} {rev : Bool} {a z : Part} {rows : List NativeAnchorFringeAssembly.Row} {s d : NatState}
    (act:Actual R top base rev a rows s) (f:Update (touched rev) top n s d) (cursor:d.mem 6=top+n)
    (heap:placedPart R (top+n) d.mem (d.mem (acc rev)) z) : Actual R (top+n) base rev z rows d := by
  obtain ⟨low,hi,table_,pb,sz,_,_⟩:=act
  have fixed (j : ℕ) (l:128 ≤ j) (h:j<top) := f.1 j (fun mem=>by have :=regSmall rev j mem;omega) (.inl h)
  refine ⟨low,by omega,?_,(crossReg f (by omega) 46 (by decide) (by cases rev <;>decide)).trans pb,
    (crossReg f (by omega) 47 (by decide) (by cases rev <;>decide)).trans sz,cursor,heap⟩
  intro i lt;obtain ⟨a,b⟩:=table_ i lt
  exact ⟨(fixed _ (by omega) (by omega)).trans a,(fixed _ (by omega) (by omega)).trans b⟩
private theorem stepOne {R top base i : ℕ} {rev : Bool} {a : Part} {rows : List NativeAnchorFringeAssembly.Row} {s : NatState}
    (act:Actual R top base rev a rows s) (room:top+18<R) (lt:i<rows.length) (cursor:s.mem 48=i) (sizes:∀x∈rows,x.1<R ∧ x.2<R)
    (space:∀ax,tally ax a+weight ax (.leaf (payload rows[ord rev rows.length i]!))<R) :
    let row:=rows[ord rev rows.length i]!
    ∃ k n d,k ≤ 30 ∧ n ≤ 18 ∧ BEval R (body rev) s k d ∧ Update (touched rev) top n s d ∧ d.mem 48=i+1 ∧ Actual R (top+n) base rev (addRow rev a row) rows d := by
  intro row
  have lower:=act.1;have extent:=act.2.1;have low:128 ≤ top:=by omega
  have dim (rev : Bool) : ord rev rows.length i<rows.length:=by unfold ord;split <;>omega
  have m:row∈rows:=by unfold row;rw [getElem!_pos rows (ord rev rows.length i) (dim rev)];exact List.getElem_mem _
  have small:=sizes _ m
  have volume:row.1*row.2<R:=by have z:=space .letters;change tally .letters a+row.1*row.2<R at z;omega
  obtain ⟨t,read_,letters,one,x,y,st⟩:=getRow act (by omega) lt cursor sizes
  have arena:t.mem 6=top:=(crossReg st low 6 (by decide) (by decide)).trans act.2.2.2.2.2.1
  obtain ⟨u,new_,cursor0,leaf_,tu⟩:=newLeaf row low (by omega) ⟨small.1,small.2,volume⟩ arena letters one x y
  have inc : ({7,8,9,10}:Finset ℕ)⊆packedRegs:=by decide
  have old:Update packedRegs top 9 s u:=unionUpdate (weaker (r':=packedRegs) st inc) tu
  have accHeap:=transferPart packedSmall old low (by cases rev <;>decide : acc rev<64) (by cases rev <;>decide : acc rev∉packedRegs) act.2.2.2.2.2.2
  have where_:u.mem 50<top+9 := by have :=(placedBounds _ leaf_).2;omega
  have vp:=regVal (R:=R) u 50 _ (by decide) (by omega) rfl
  have enough (ax : Axis):weight ax (.leaf (payload row))+tally ax a<R:=by rw [Nat.add_comm];exact space ax
  have mergeSpec:=native_slice_persistent_anchor_rows.2.2.2.2.2.2
  obtain ⟨cost,n,v,mc,mn,doMerge,curV,newHeap,hv,iv,ov⟩:=mergeSpec rev R (top+9) _ _ u a (.leaf (payload row)) (reg 50) (by omega) (by omega) vp.1 vp.2 rfl cursor0 leaf_ accHeap enough
  let rs:Finset ℕ:={6,7,8,acc rev}
  have uv:Update rs (top+9) n u v:=⟨hv,iv,ov⟩
  have sv:Update (touched rev) top (9+n) s v:=unionUpdate (weaker old (by cases rev <;>decide)) (weaker uv (by cases rev <;>decide))
  have idx:v.mem 48=i:=(crossReg uv (by omega) 48 (by decide) (by cases rev <;>decide)).trans ((crossReg old low 48 (by decide) (by decide)).trans cursor)
  have changeI:=adds (regVal (R:=R) v 48 i (by decide) (by omega) idx) (litVal _ 1 (by omega))
  let d:=v.put 48 (i+1)
  have vd:Update ({48}:Finset ℕ) (top+(9+n)) 0 v d:=assign _ _ _ _ _ (by decide)
  have all:=unionUpdate sv (weaker (r':=touched rev) vd (by cases rev <;>decide))
  have atD:d.mem 6=top+(9+n):=(keeps (by decide : 6≠48)).trans (by simpa [Nat.add_assoc] using curV)
  have nv:placedPart R (top+(9+n)) v.mem (v.mem (acc rev)) (addRow rev a row):=by simpa [addRow,Nat.add_assoc] using newHeap
  have ready:=transferPart (top:=top+(9+n)) (n:=0) (show ∀j∈({48}:Finset ℕ),j<64 by decide) vd (by omega) (by cases rev <;>decide : acc rev<64) (by cases rev <;>decide : acc rev∉({48}:Finset ℕ)) nv
  exact ⟨_,9+n,d,by omega,by omega,.seq read_ (.seq new_ (.seq doMerge (.seq (setVal changeI) (.skip _)))),all,by simp [d,NatState.put],actNext act all atD ready⟩
private def order (rev : Bool) (rows : List NativeAnchorFringeAssembly.Row) := if rev then rows.reverse else rows
private theorem ordLength (rev : Bool) (xs : List NativeAnchorFringeAssembly.Row) : (order rev xs).length=xs.length := by cases rev <;>simp [order]
private theorem nextWord {rev : Bool} (xs : List NativeAnchorFringeAssembly.Row) {i : ℕ} (hi:i<xs.length) :
    (order rev xs)[i]'(by rwa [ordLength])=xs[ord rev xs.length i]! := by
  cases rev <;> simp only [order,ord,Bool.false_eq_true,if_false,if_true]
  · exact (getElem!_pos xs i hi).symm
  · rw [List.getElem_reverse];simp [getElem!_pos xs (xs.length-(i+1)) (by omega : xs.length-(i+1)<xs.length),Nat.sub_sub,Nat.add_comm]
private theorem runRows {R base : ℕ} {rev : Bool} {rows : List NativeAnchorFringeAssembly.Row} (rem i top : ℕ)
    (a : Part) (s : NatState) (act:Actual R top base rev a rows s) (room:top+18*rem+10<R)
    (bounds:∀x∈rows,x.1<R ∧ x.2<R) (fits:∀ax,tally ax a+mass ax ((order rev rows).drop i)<R) (len:i+rem=rows.length) (cursor:s.mem 48=i) :
    ∃ k n d,k ≤ 1+32*rem ∧ n ≤ 18*rem ∧ BEval R (walk rev) s k d ∧ d.mem 6=top+n ∧
      placedPart R (top+n) d.mem (d.mem (acc rev)) (NativeAnchorFringeAssembly.build rev a ((order rev rows).drop i)) ∧ Update (touched rev) top n s d := by
  induction rem generalizing i top a s with
  | zero=>
    have full:i=rows.length:=by omega
    have low:=act.1;have hi:=act.2.1
    have vi:=regVal (R:=R) s 48 i (by decide) (by omega) cursor
    have vn:=regVal (R:=R) s 47 rows.length (by decide) (by omega) act.2.2.2.2.1
    refine ⟨1,0,s,by simp,by simp,.stop ⟨vi.1,vn.1⟩ (by rw [vi.2,vn.2,full]),act.2.2.2.2.2.1,?_,idle _ _ _⟩
    rw [List.drop_of_length_le (by rw [ordLength,full])];exact act.2.2.2.2.2.2
  | succ rem ih=>
    have hi:i<rows.length:=by omega
    have low:=act.1;have range:=act.2.1
    have vi:=regVal (R:=R) s 48 i (by decide) (by omega) cursor
    have vn:=regVal (R:=R) s 47 rows.length (by decide) (by omega) act.2.2.2.2.1
    let row:=rows[ord rev rows.length i]!
    have todo:(order rev rows).drop i=row::(order rev rows).drop (i+1):=by
      rw [List.drop_eq_getElem_cons (by rwa [ordLength] : i<(order rev rows).length),nextWord rows hi]
    have safe (ax : Axis):tally ax a+weight ax (.leaf (payload row))+mass ax ((order rev rows).drop (i+1))<R:=by
      have :=fits ax;rw [todo,consMass] at this;omega
    obtain ⟨k,n,u,costN,spaceN,run_,su,idx,ready⟩:=stepOne act (by omega) hi cursor bounds (fun ax=>(Nat.le_add_right _ _).trans_lt (safe ax))
    obtain ⟨q,m,d,costM,spaceM,tail_,ptr,heap,ud⟩:=ih (i+1) (top+n) (addRow rev a row) u ready (by omega)
      (fun ax=>by rw [addMass];exact safe ax) (by omega) idx
    refine ⟨_,n+m,d,by omega,by omega,.more ⟨vi.1,vn.1⟩ (by rw [vi.2,vn.2];exact hi) run_ tail_,by simpa [Nat.add_assoc] using ptr,?_,unionUpdate su ud⟩
    rw [todo,←Nat.add_assoc];exact heap
private theorem natural : NativeAnchorFringeAssembly.Spec := by
  intro R top base rev a xs s act cap_ words sizes z
  let d:=s.put 48 0;let rs:Finset ℕ:={48}
  have ptr:=act.2.2.2.2.2.1
  have lower:=act.1;have range:=act.2.1
  have sd:Update rs top 0 s d:=assign _ _ _ _ _ (by decide)
  have old:=transferPart (show ∀j∈rs,j<64 by decide) sd (by omega) (by cases rev <;>decide : acc rev<64) (by cases rev <;>decide : acc rev∉rs) act.2.2.2.2.2.2
  have f:Update (touched rev) top 0 s d:=weaker sd (by cases rev <;>decide)
  have ready:=actNext act f ((keeps (by decide : 6≠48)).trans ptr) old
  have fit (ax : Axis):tally ax a+mass ax ((order rev xs).drop 0)<R:=by cases rev <;>simpa [order,reverseMass] using sizes ax
  obtain ⟨k,n,t,tc,sc,ev,loc,h,dt⟩:=runRows xs.length 0 top a d ready cap_ words fit (Nat.zero_add _) (by simp [d,NatState.put])
  have all:Update (touched rev) top n s t:=by simpa using unionUpdate f dt
  exact ⟨_,n,t,by omega,sc,.seq (setVal (litVal _ 0 (by omega))) ev,loc,by simpa only [List.drop_zero,order,z] using h,all.2.1,all.2.2,all.1⟩
private theorem regAll : ∀i∈NativeAnchorFringeAssembly.regs,i<64:=by decide
private theorem buildMass (rev : Bool) (a : Part) (xs : List NativeAnchorFringeAssembly.Row) (axis : Axis) :
    tally axis (NativeAnchorFringeAssembly.build rev a xs)=tally axis a+mass axis xs := by
  induction xs generalizing a with
  | nil=>simp [NativeAnchorFringeAssembly.build,mass,total]
  | cons x xs ih=>change tally _ (NativeAnchorFringeAssembly.build rev (addRow rev a x) xs)=_;rw [ih,addMass,consMass,Nat.add_assoc]
private theorem content : SliceSpec := by
  intro w ops l r le hi top view part j global first amount left right
  obtain ⟨_,_,_,_,_,rows,_,_,budget⟩:=indexed_two_fringe_substring w ops l r le hi
  change view.rows (parseRuns top)=parseRuns part at rows
  change view.left.length+view.right.length ≤ 2*(ops.length+1) at budget
  have middle:=native_slice_persistent_anchor_rows.2.2.2.2.1 j.globalTree j.lo j.count
  let mid:=sectionTree j.lo j.count j.globalTree
  let lhs:=NativeAnchorFringeAssembly.build true mid j.left.reverse
  have la:=appendShape true mid j.left.reverse;have ra:=appendShape false lhs j.right
  have lc:flat lhs=j.left.map payload++flat mid:=by simpa [lhs] using la.1
  have rc:flat j.tree=flat lhs++j.right.map payload:=by simpa [NativeAnchorFringeAssembly.Job.tree,materialize,lhs,mid] using ra.1
  have size:j.left.length+j.right.length ≤ 2*(ops.length+1):=by simpa [left,right,pack] using budget
  refine ⟨?_,?_,size⟩
  · rw [rc,lc,show flat mid=_ from middle.1,global,first,amount,left,right,←rows]
    simp [pack,SubstringFringeView.RowView.rows,List.map_drop,List.map_take,List.append_assoc]
  · have ldepth : depth lhs ≤ depth mid+j.left.length:=by simpa using la.2
    have rdepth : depth j.tree ≤ depth lhs+j.right.length:=ra.2
    have bound:depth mid ≤ 4*depth j.globalTree+3:=middle.2
    omega
private def argRegs : Finset ℕ:={46,47,53,54}
private theorem sideRun {R top base : ℕ} (rev : Bool) (a : Part) (xs : List NativeAnchorFringeAssembly.Row) (s : NatState)
    (low:128 ≤ base) (extent:base+2*xs.length ≤ top) (room:top+18*xs.length+10<R)
    (tab:table base xs s.mem) (pointer:s.mem (if rev then 38 else 40)=base) (len:s.mem (if rev then 39 else 41)=xs.length)
    (arena:s.mem 6=top) (heap:placedPart R top s.mem (s.mem (acc (!rev))) a)
    (sizes:∀r∈xs,r.1<R ∧ r.2<R) (fits:∀axis,tally axis a+mass axis xs<R) :
    let out:=NativeAnchorFringeAssembly.build rev a (order rev xs)
    ∃ k n d,k ≤ 5+32*xs.length ∧ n ≤ 18*xs.length ∧ BEval R (sideCmd rev) s k d ∧
      d.mem 6=top+n ∧ placedPart R (top+n) d.mem (d.mem (acc rev)) out ∧ Update NativeAnchorFringeAssembly.regs top n s d := by
  intro z
  let h:=s.mem (acc (!rev))
  let t:=s.put (acc rev) h;let u:=t.put 46 base;let v:=u.put 47 xs.length
  have high:128 ≤ top:=by omega
  have aa:∀i∈argRegs,i<64:=by decide
  have st:Update argRegs top 0 s t:=assign _ _ _ _ _ (by cases rev <;>decide)
  have tu:Update argRegs top 0 t u:=assign _ _ _ _ _ (by decide)
  have uv:Update argRegs top 0 u v:=assign _ _ _ _ _ (by decide)
  have sv:=unionUpdate st (unionUpdate tu uv)
  have rb:h<top:=boundPtr a heap (by omega)
  have va:=regVal (R:=R) s (acc (!rev)) h (by cases rev <;>decide) (by omega) rfl
  have vb:=regVal (R:=R) t (if rev then 38 else 40) base (by cases rev <;>decide) (by omega)
    ((crossReg st high _ (by cases rev <;>decide) (by cases rev <;>decide)).trans pointer)
  have vc:=regVal (R:=R) u (if rev then 39 else 41) xs.length (by cases rev <;>decide) (by omega)
    ((crossReg (unionUpdate st tu) high _ (by cases rev <;>decide) (by cases rev <;>decide)).trans len)
  have args:BEval R (sideArgs rev) s 3 v:=.seq (setVal va) (.seq (setVal vb) (.seq (setVal vc) (.skip _)))
  have hp:v.mem (acc rev)=h:=by cases rev <;>simp [v,u,t,acc,NatState.put]
  have actual:Actual R top base rev a xs v:=by
    refine ⟨low,extent,?_,by simp [v,u,NatState.put],by simp [v,NatState.put],(crossReg sv high _ (by decide) (by decide)).trans arena,?_⟩
    · intro i hi;have f (x : ℕ) (l:128≤x) (upper:x<top) := sv.1 x (by intro h;have :=aa _ h;omega) (.inl upper)
      exact ⟨(f _ (by omega) (by omega)).trans (tab i hi).1,(f _ (by omega) (by omega)).trans (tab i hi).2⟩
    · rw [hp];exact movePart aa heap sv
  obtain ⟨k,n,d,time_,words_,ev,ptr,out,ii,oo,hold⟩:=natural R top base rev a xs v actual room sizes fits
  have vd:Update (touched rev) top n v d:=⟨hold,ii,oo⟩
  have all:Update NativeAnchorFringeAssembly.regs top n s d:= by
    simpa using unionUpdate (weaker (r':=NativeAnchorFringeAssembly.regs) sv (by decide)) (weaker (r':=NativeAnchorFringeAssembly.regs) vd (by cases rev <;>decide))
  exact ⟨_,n,d,by omega,words_,.seq args ev,ptr,out,all⟩
private theorem keepTable {RSet : Finset ℕ} {top n base : ℕ} {s d : NatState} {xs : List NativeAnchorFringeAssembly.Row}
    (sm:∀i∈RSet,i<64) (f:Update RSet top n s d) (low:128 ≤ base) (extent:base+2*xs.length ≤ top) (before:table base xs s.mem) :
    table base xs d.mem := by
  intro i hi
  have far (j : ℕ) (l:128≤j) (h:j<top) := f.1 j (fun ha=>by have :=sm _ ha;omega) (.inl h)
  exact ⟨(far _ (by omega) (by omega)).trans (before i hi).1,(far _ (by omega) (by omega)).trans (before i hi).2⟩
private theorem assembly : AssemblySpec := by
  intro R j s ok
  have low:=ok.leftArea.1;have lend:=ok.leftArea.2;have rlow:=ok.rightArea.1;have rend:=ok.rightArea.2
  have lowTop:128 ≤ j.top:=by omega
  have limit:=ok.space;unfold NativeAnchorFringeAssembly.Job.cells at limit
  obtain ⟨cur,p,lo,len,lb,ls,rb,rs⟩:=ok.parameters
  obtain ⟨k,n,u,costN,spaceN,cut_,topU,middle,ii,oo,hold⟩:=native_slice_persistent_anchor_rows.2.2.1 R j.top j.root j.lo j.count j.globalTree s lowTop (by omega) ok.first ok.length ok.heap cur p lo len
  have su:Update NativeAnchorFringeAssembly.regs j.top n s u:=weaker (show Update NativeAnchorRowSplit.regs j.top n s u from ⟨hold,ii,oo⟩) (by decide)
  let m:=sectionTree j.lo j.count j.globalTree
  let l:=NativeAnchorFringeAssembly.build true m j.left.reverse
  have lc (r) (mem:r∈j.left) := ok.sizes r (List.mem_append_left _ mem)
  have rc (r) (mem:r∈j.right) := ok.sizes r (List.mem_append_right _ mem)
  have sizes (axis : Axis) : tally axis m+mass axis j.left<R:=by have z:=ok.measures axis;change tally axis m+mass axis j.left+_ < R at z;omega
  obtain ⟨kl,nl,v,bc,sc,left_,ptr,tree,uv⟩:=sideRun true m j.left u low (by omega) (by omega)
    (keepTable regAll su low lend ok.leftTable) ((crossReg su lowTop 38 (by decide) (by decide)).trans lb)
    ((crossReg su lowTop 39 (by decide) (by decide)).trans ls) topU middle lc sizes
  have sv:=unionUpdate su uv
  have newTop:v.mem 6=j.top+(n+nl):=by simpa [Nat.add_assoc] using ptr
  have source:placedPart R (j.top+(n+nl)) v.mem (v.mem 54) l:=by simpa [order,acc,l,Nat.add_assoc] using tree
  have remaining (axis : Axis) : tally axis l+mass axis j.right<R:=by simpa [l,buildMass,reverseMass,m] using ok.measures axis
  obtain ⟨kr,nr,d,dc,ds,right_,loc,out,vd⟩:=sideRun false l j.right v rlow (by omega) (by omega)
    (keepTable regAll sv rlow rend ok.rightTable) ((crossReg sv lowTop 40 (by decide) (by decide)).trans rb)
    ((crossReg sv lowTop 41 (by decide) (by decide)).trans rs) newTop source rc remaining
  have all:=unionUpdate sv vd
  refine ⟨_,(n+nl)+nr,d,?_,?_,.seq cut_ (.seq left_ (.seq right_ (.skip _))),by simpa [Nat.add_assoc] using loc,?_,all.2.1,all.2.2,all.1⟩
  · unfold NativeAnchorFringeAssembly.Job.ticks;omega
  · unfold NativeAnchorFringeAssembly.Job.cells;omega
  · simpa only [NativeAnchorFringeAssembly.Job.tree,materialize,order,Bool.false_eq_true,if_false,acc,if_false,l,m,Nat.add_assoc] using out
private theorem hasRoom : NativeAnchorFringeAssembly.program.room := by
  have sectionRoom:=native_slice_persistent_anchor_rows.2.2.2.2.2.1
  have leaf:leafCmd.room:=(native_measured_anchor_allocation 256 128 (⟨fun _=>0,[],[]⟩ : NatState)).2.2.2.2.1
  have fork:forkCmd.room:=(native_measured_anchor_allocation 256 128 (⟨fun _=>0,[],[]⟩ : NatState)).2.2.2.2.2
  dsimp only [NativeAnchorFringeAssembly.program,sideCmd,sideArgs,attach,walk,body,readPayload,entry,NativeAnchorFringeAssembly.index,fresh,merge,pairArgs,acc,cmds,Cmd.room,Expr.need]
  repeat' first | exact sectionRoom | exact fork | exact leaf | apply And.intro | trivial | decide
private theorem linked : NativeAnchorFringeAssembly.LinkedSpec := by
  intro σ w j s ready wide P ω pc c entry code start
  obtain ⟨k,n,u,costN,spaceN,ev,ptr,out,ii,oo,hold⟩:=assembly (cap σ) j s ready
  obtain ⟨ticks,pay,last,fin,inside,resources⟩:=native_command_link _ hasRoom σ w wide s u k ev P ω pc c entry code start
  refine ⟨ticks,n,pay.trans (Nat.mul_le_mul_left _ costN),spaceN,last,(fin.mem 6 (.inl (by decide))).trans ptr,?_,fin.input.trans (ii.trans start.input.symm),fin.output.trans (oo.trans start.output.symm),?_,fun i h=>(inside i h).2.2,resources⟩
  · have eq:((DynBrooks.run P ω c ticks).mem 53).toNat=u.mem 53:=fin.mem _ (.inl (by decide))
    rw [eq];cases e:j.tree with
    | none=>rwa [e] at out
    | some tree=>
      rw [e] at out;exact (native_measured_anchor_allocation (cap σ) (j.top+n) u).2.1 tree _ _ _ out le_rfl (fun i hi _=>fin.mem _ (.inr hi))
  · intro j ext nr far;exact BitVec.eq_of_toNat_eq ((fin.mem j ext).trans ((hold j nr far).trans (start.mem j ext).symm))
theorem solution : NativeAnchorFringeAssembly.Spec ∧ AssemblySpec ∧ SliceSpec ∧ NativeAnchorFringeAssembly.LinkedSpec ∧ NativeAnchorFringeAssembly.program.room := by
  exact ⟨natural,assembly,content,linked,hasRoom⟩

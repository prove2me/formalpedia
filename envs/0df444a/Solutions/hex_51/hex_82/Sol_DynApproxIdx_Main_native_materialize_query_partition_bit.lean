-- Prove2me | solution 1 for DynApproxIdx.Main.native_materialize_query_partition_bit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:10:33.739886+00:00
-- url     : https://prove2.me/submissions/71b96c1e-320c-4a8d-9b0d-2dc3024402c3

import Definitions.hex_7c.hex_a8.Def_DynApproxIdx_Main_NativeMaterializedQuerySide
import Theorems.hex_06.hex_d9.Thm_DynApproxIdx_Main_native_query_side_lookup_register_frame
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeMaterializedQuerySide
open RangeTree.RAM.Expr (reg)
open NativeLazyParseSide (cell)
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000
private theorem keep (s : NatState) (r v i : ℕ) (ne : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne ne]
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R : ℕ} (s : NatState) (x : ℕ) (bound : x<R) : V R s (.lit x) x := ⟨bound,rfl⟩
private theorem regV {R : ℕ} (s : NatState) (r x : ℕ) (lo : r<64) (bound : x<R) (eq : s.mem r=x) : V R s (reg r) x := ⟨⟨Or.inl lo,eq.trans_lt bound⟩,eq⟩
private theorem plusV {R x y : ℕ} {s : NatState} {a b : Expr} (l : V R s a x) (r : V R s b y) : V R s (a+b) (x+y) :=
  ⟨⟨l.1,r.1⟩,congrArg₂ Nat.add l.2 r.2⟩
private theorem loadV {R j x : ℕ} {s : NatState} {e : Expr} (addr : V R s e j) (high : 128 ≤ j) (bound : x<R) (eq : s.mem j=x) : V R s (.load e) x := by
  have v : s.mem (e.eval s.mem)=x := addr.2 ▸ eq
  exact ⟨⟨addr.1,Or.inr (addr.2 ▸ high),v.trans_lt bound⟩,v⟩
private theorem setV {R r x : ℕ} {s : NatState} {e : Expr} (v : V R s e x) : BEval R (.set r e) s 1 (s.put r x) := by obtain ⟨fit,rfl⟩:=v;exact .set fit
private theorem storeV {R x j : ℕ} {s : NatState} {a e : Expr} (addr : V R s a j) (high : 128 ≤ j) (v : V R s e x) :
    BEval R (.store a e) s 1 (s.put j x) := by
  have ev : BEval R (.store a e) s 1 (s.put (a.eval s.mem) (e.eval s.mem)) := .store addr.1 (Or.inr (addr.2 ▸ high)) v.1
  rwa [addr.2,v.2] at ev

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem rightAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private theorem roomRoute : route.room := by norm_num [route,flag,choosePair,appendPair,Cmd.room,Expr.need]
private theorem roomClear : clear.room := by norm_num [clear,pop,Cmd.room,Expr.need] <;> decide
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;>simpa [cell,side,flag] using h
theorem solution : NativeMaterializedQuerySide.Spec := by
  intro σ w N base id top pc dst p perm temp P ω c pos wide sw rb lay idN topB topFit dstLo dstHi here atPC ins reg59 permOK tempOK
  let a:=perm id
  let t:=temp id
  let prior:=a.or t
  let val:=NativeLazyParseSide.chosen prior (ω c.coinPos)
  let added:=extra p id a.isSome t.isSome
  obtain ⟨k,bound,hpc,sv,coins,persist,tmp,ptr,log,ui,uo,hFrame,lFrame,active,peak⟩:=
    native_query_side_lookup_register_frame σ w N base id top pc p perm temp P ω c pos wide rb lay idN topB topFit
      (leftAt (B:=save.emit.code (lookupEnd pc)) here) atPC ins permOK tempOK
  let u:=run P ω c k
  let s:=observe u
  let x:=(NativeLazyParseSide.word (w:=w) val).toNat
  let z:=s.put (dst+id) x
  have dstLimit : dst+id < p.persistentSide := by omega
  obtain ⟨floor,l1,l2,l3,l4,l5⟩:=lay
  have xSmall : x<cap σ := by
    have r := l5
    dsimp [x,NativeLazyParseSide.word]
    split <;> simp [BitVec.toNat_one,pos] <;> omega
  have k59 : s.mem 59=dst := (congrArg BitVec.toNat (lFrame 59 (by decide) (by decide))).trans reg59
  have k55 : s.mem 55=id := (congrArg BitVec.toNat (lFrame 55 (by decide) (by decide))).trans ins.2.2.2.2.1
  have k56 : s.mem 56=x := congrArg BitVec.toNat sv
  have add:=plusV (regV (R:=cap σ) s 59 dst (by decide) (by omega) k59)
    (regV s 55 id (by decide) (by omega) k55)
  have runSave : BEval (cap σ) save s 1 z := storeV add (by omega) (regV s 56 x (by decide) xSmall k56)
  have len : (lookupCode pc).length=route.emit.size+12 := by simp [lookupCode,NativeLazyParseSide.code,blen]
  have atSave := rightAt (A:=lookupCode pc) (B:=save.emit.code (lookupEnd pc)) here
  rw [len,←Nat.add_assoc] at atSave
  obtain ⟨m,mt,pcEnd,link,inside,mp⟩:=native_command_link save (by simp [save,Cmd.room,Expr.need])  σ w sw s z 1 runSave P ω (lookupEnd pc) u hpc atSave ⟨fun _ _=>rfl,rfl,rfl⟩
  let d:=run P ω u m
  have equal : run P ω c (k+m)=d := splitTime P ω c k m
  have tailM (i : ℕ) (r : Outside 64 i) : (d.mem i).toNat=z.mem i := link.mem i r
  have after (i : ℕ) (r : Outside 64 i) (avoid : i≠dst+id) : d.mem i=u.mem i := by
    apply BitVec.eq_of_toNat_eq
    exact (tailM i r).trans (keep _ _ _ _ avoid)
  have target : d.mem (dst+id)=NativeLazyParseSide.word val := by
    apply BitVec.eq_of_toNat_eq
    rw [tailM _ (.inr (by omega))]
    simp [z,NatState.put,x]
  have sameCache (side flag : ℕ) (known : NativeLazyParseSide.Cache) (sl:p.persistentSide ≤ side) (fl:p.persistentSide ≤ flag)
      (ok : NativeLazyParseSide.cached u.mem side flag N known) : NativeLazyParseSide.cached d.mem side flag N known := by
    intro i hi
    exact copyCell _ (after _ (.inr (by omega)) (by omega)) (after _ (.inr (by omega)) (by omega)) (ok i hi)
  have logD : logAt top added (observe d).mem := by
    intro i hi
    exact (congrArg BitVec.toNat (after (top+i) (.inr (by omega)) (by omega))).trans (log i hi)
  refine ⟨k+m,by omega,?_⟩
  dsimp only
  rw [equal]
  refine ⟨pcEnd,target,(mp m le_rfl).1.trans coins,sameCache _ _ _ le_rfl (by omega) persist,sameCache _ _ _ (by omega) (by omega) tmp,
    (congrArg BitVec.toNat (after 60 (.inl (by decide)) (by omega))).trans ptr,logD,link.input.trans ui,link.output.trans uo,
    fun j lo neq rg skip=>(after j (.inr lo) neq).trans (hFrame j lo rg skip),
    fun j lo other=>(after j (.inl lo) (by omega)).trans (lFrame j lo other),?_,?_⟩
  · intro j hj
    by_cases small : j<k
    · exact active _ small
    · have eq : run P ω c j=run P ω u (j-k) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
      rw [eq];exact (inside _ (by omega)).2.2
  · intro j hj
    by_cases small : j≤k
    · have cast : (k:ℕ∞) ≤ (↑(k+m):ℕ∞) := by exact_mod_cast (show k≤k+m by omega)
      apply (peak j small).trans;gcongr
    · have eq : run P ω c j=run P ω u (j-k) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
      have boundJ : j-k ≤ m := by omega
      rw [eq]
      calc
        _ ≤ usedCells u+↑(j-k) := (mp _ boundJ).2
        _ ≤ usedCells c+↑k+7+↑m := by gcongr;exact peak k le_rfl
        _ = usedCells c+↑(k+m)+7 := by push_cast;ac_rfl

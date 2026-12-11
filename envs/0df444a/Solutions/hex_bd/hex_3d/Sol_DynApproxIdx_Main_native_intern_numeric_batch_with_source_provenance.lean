-- Prove2me | solution 1 for DynApproxIdx.Main.native_intern_numeric_batch_with_source_provenance
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:26:38.954938+00:00
-- url     : https://prove2.me/submissions/3081be70-aa43-4e65-855e-cf996132291b

import Definitions.hex_c4.hex_41.Def_DynApproxIdx_Main_NativeNumericBatchProvenance
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
import Theorems.hex_a0.hex_c2.Thm_DynApproxIdx_Main_native_intern_signature_with_source_provenance
import Theorems.hex_6b.hex_73.Thm_DynApproxIdx_Main_native_persistent_signature_intern
import Theorems.hex_f2.hex_14.Thm_DynApproxIdx_Main_ordered_signature_name_interning

open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence NativeOrderedLookup
open RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.SignatureProvenance (optional roots)
set_option maxHeartbeats 3200000

namespace ProvenanceBatchArena
theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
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
theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
end ProvenanceBatchArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact ProvenanceBatchArena.monotonePlaced _ p le heap
private theorem sameRoots {B R bound : ℕ} (t : Table) (s d : NatState) (r q : ℕ)
    (heap : optionPlaced B R bound s r t) (ptr : d.mem q=s.mem r)
    (same : ∀j,128 ≤ j → j < bound → d.mem j=s.mem j) : optional d q t=optional s r t := by
  apply (native_transport_signature_reachable_records.2.2 B R bound B bound r q s d t heap le_rfl le_rfl ptr ?_).2
  intro j hj i hi
  have limits : 128 ≤ j ∧ j+13 ≤ bound := by
    cases t with
    | none=>exact (Finset.notMem_empty _ hj).elim
    | some x=>exact native_transport_signature_reachable_records.2.1 B R bound (s.mem r) s.mem (encode x) heap j hj
  exact same _ (by omega) (by omega)

private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (ProvenanceBatchArena.before _ p).2;omega
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)

private theorem arrCat {m : ℕ → ℕ} {p a b} : wordsAt m p (a++b) ↔ wordsAt m p a ∧ wordsAt m (p+a.length) b := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hl : i<(a++b).length := by simp;omega
      rw [h i hl,getElem!_pos (a++b) i hl,getElem!_pos a i hi,List.getElem_append_left hi]
    · intro i hi
      have hl : a.length+i<(a++b).length := by simp;omega
      rw [Nat.add_assoc,h (a.length+i) hl,getElem!_pos (a++b) (a.length+i) hl,getElem!_pos b i hi,List.getElem_append_right (by omega : a.length≤a.length+i)]
      simp
  · rintro ⟨hl,hr⟩ i hi
    rw [List.length_append] at hi
    by_cases small : i<a.length
    · rw [hl _ small,getElem!_pos a i small,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_left small]
    · have good : i-a.length<b.length := by omega
      rw [show p+i=p+a.length+(i-a.length) by omega,hr _ good,getElem!_pos b (i-a.length) good,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_right (by omega)]

private theorem recLen (width : ℕ → ℕ) (x : Item) : (descriptor width x).length=6 := by
  cases x with | keep => rfl | make k => cases k <;> rfl
private theorem recordLen (width : ℕ → ℕ) (xs : List Item) : (records width xs).length=6*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change (descriptor width x++records width xs).length=6*(xs.length+1);rw [List.length_append,recLen,ih];omega
private theorem regVal {s : NatState} {R r} (small : r<64) (v : s.mem r<R) : (reg r).small R s.mem := ⟨Or.inl small,v⟩
private theorem cellVal {s : NatState} {R r p} (i : ℕ) (small : r<64) (ptr : s.mem r=p) (big : 128 ≤ p) (ad : p+i<R)
    (v : s.mem (p+i)<R) : (cell r i).small R s.mem := by
  refine ⟨⟨regVal small (by omega),by change i<R;omega⟩,Or.inr ?_,?_⟩
  · change 128 ≤ s.mem r+i;omega
  · change s.mem (s.mem r+i)<R;rwa [ptr]
private def chooseRegs := insert 50 internRegs
private theorem chooseLow {j : ℕ} (hj : 128 ≤ j) : j∉chooseRegs := by
  simp [chooseRegs,internRegs,spliceRegisters,splitRegisters,joinWorkRegs];omega
private theorem fillLow {j : ℕ} (hj : 128 ≤ j) : j∉fillRegs := by
  simp [fillRegs,internRegs,spliceRegisters,splitRegisters,joinWorkRegs];omega
private theorem digitsStored (w : ℕ→ℕ) (k : Key) (m : ℕ→ℕ) (q : ℕ) (a : wordsAt m q (descriptor w (.make k))) :
    m q=(parts k).1 ∧ m (q+1)=(parts k).2.1 ∧ m (q+2)=(parts k).2.2 := by
  cases k <;> exact ⟨by simpa [descriptor,parts] using a 0 (by simp [descriptor]),a 1 (by simp [descriptor]),a 2 (by simp [descriptor])⟩

private theorem next (R B top q N : ℕ) (width : ℕ→ℕ) (t : Table) (x : Item) (s : NatState)
    (safe : B^3<R) (bf : B<R) (big : 128 ≤ top) (space : top+wordCharge N<q) (cap : q+6<R) (cnt : count t≤N) (small : N+1<R)
    (good : valid t) (key : ready B x) (radix : s.mem 1=B) (free : s.mem 6=top) (cursor : s.mem 59=q)
    (root : optionPlaced B R top s 50 t) (rec : wordsAt s.mem q (descriptor width x)) :
    let a:=NumericParsePass.put t x
    ∃ (cost words : ℕ) (d : NatState),cost≤1800*(logBound N)^2+5 ∧ words≤wordCharge N ∧ BEval R chooseName s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ d.mem 56=a.1 ∧ a.1<R ∧
      optionPlaced B R (top+words) d 50 a.2 ∧ valid a.2 ∧ count a.2≤count t+1 ∧
      (∀j,j∈optional d 50 a.2 → j < top → j∈optional s 50 t) ∧
      ∀j,j∉chooseRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  have cmp : (3 : Expr).small R s.mem := by change 3<R;omega
  cases x with
  | keep id =>
    have val : s.mem (q+1)=id := rec 1 (by simp [descriptor])
    have tag : s.mem (q+0)=3 := rec 0 (by simp [descriptor])
    change id<B at key
    have readT:=cellVal (s:=s) (p:=q) (R:=R) 0 (by decide : 59<64) cursor (by omega) (by omega) (by omega)
    have readI:=cellVal (s:=s) (p:=q) (R:=R) 1 (by decide : 59<64) cursor (by omega) (by omega) (by omega)
    let d:=s.put 56 id
    have set : BEval R (.set 56 (cell 59 1)) s 1 d := by
      have step : BEval R (.set 56 (cell 59 1)) s 1 _ := .set readI
      simpa [d,cell,pointer,Expr.eval,Op.nat,cursor,val] using step
    have df {j : ℕ} (ne : j≠56) : d.mem j=s.mem j := by simp [d,NatState.put,Function.update_of_ne ne]
    have action : BEval R chooseName s 2 d := Executes.no (a:=cell 59 0) (b:=(3 : Expr)) (s:=s) ⟨readT,cmp⟩
      (by change 3 ≤ s.mem (s.mem 59+0);rw [cursor,tag]) set
    refine ⟨2,0,d,by omega,by omega,action,rfl,rfl,?_,by change d.mem 56=id;simp [d,NatState.put],by change id<R;omega,?_,good,by change count t≤count t+1;omega,?_,?_⟩
    · simpa only [Nat.add_zero] using (df (by decide : 6≠56)).trans free
    · exact optTransport _ s d 50 50 root (by omega) (df (by decide)) (fun j hj _ => df (by omega))
    · intro j hj _
      change j∈optional d 50 t at hj
      exact (sameRoots t s d 50 50 root (df (by decide)) (fun _ lo _=>df (by omega))) ▸ hj
    · intro j nr _;apply df;intro h;subst j;exact nr (by decide)
  | make k =>
    obtain ⟨r0,r1,r2⟩:=digitsStored width k s.mem q rec
    have k0:=key.1;have k1:=key.2.1;have k2:=key.2.2
    have tagLt : (parts k).1<3 := by cases k <;> simp [parts]
    let a:=s.put 7 (parts k).1
    let b:=a.put 8 (parts k).2.1
    let u:=b.put 9 (parts k).2.2
    have af {j : ℕ} (ne : j≠7) : a.mem j=s.mem j := by simp [a,NatState.put,Function.update_of_ne ne]
    have bfr {j : ℕ} (ne : j≠8) : b.mem j=a.mem j := by simp [b,NatState.put,Function.update_of_ne ne]
    have uf {j : ℕ} (n7 : j≠7) (n8 : j≠8) (n9 : j≠9) : u.mem j=s.mem j := by simp [u,b,a,NatState.put,Function.update_of_ne,n7,n8,n9]
    have a59:=(af (by decide : 59≠7)).trans cursor
    have b59:=(bfr (by decide : 59≠8)).trans a59
    have a1:=(af (by omega : q+1≠7)).trans r1
    have b2:=(bfr (by omega : q+2≠8)).trans ((af (by omega : q+2≠7)).trans r2)
    have rd0:=cellVal (s:=s) (p:=q) (R:=R) 0 (by decide : 59<64) cursor (by omega) (by omega) (by simpa only [Nat.add_zero,r0] using k0.trans bf)
    have rd1:=cellVal (s:=a) (p:=q) (R:=R) 1 (by decide : 59<64) a59 (by omega) (by omega) (by omega)
    have rd2:=cellVal (s:=b) (p:=q) (R:=R) 2 (by decide : 59<64) b59 (by omega) (by omega) (by omega)
    have set0 : BEval R (.set 7 (cell 59 0)) s 1 a := by
      have step : BEval R (.set 7 (cell 59 0)) s 1 _ := .set rd0
      simpa [a,cell,pointer,Expr.eval,Op.nat,cursor,r0] using step
    have set1 : BEval R (.set 8 (cell 59 1)) a 1 b := by
      have step : BEval R (.set 8 (cell 59 1)) a 1 _ := .set rd1
      simpa [b,cell,pointer,Expr.eval,Op.nat,a59,a1] using step
    have set2 : BEval R (.set 9 (cell 59 2)) b 1 u := by
      have step : BEval R (.set 9 (cell 59 2)) b 1 _ := .set rd2
      simpa [u,cell,pointer,Expr.eval,Op.nat,b59,b2] using step
    have old := optTransport _ s u 50 50 root le_rfl (uf (by decide) (by decide) (by decide)) (fun j hj _ => uf (by omega) (by omega) (by omega))
    have L : nameLog t≤logBound N := Nat.add_le_add_right (Nat.log_mono_right (show count t+2≤N+2 by omega) : Nat.log 2 (count t+2)≤_) 1
    have capL := Nat.pow_le_pow_left L 2
    change top+1120*(logBound N)^2<q at space
    obtain ⟨n,w,v,nt,wt,act,vi,vo,v6,v56,vr,_,_,oldNodes,vf⟩ := native_intern_signature_with_source_provenance.1 R B top t k u safe bf key big (by omega) (by change count t+1<R;omega) good.1
      ((uf (by decide) (by decide) (by decide)).trans free) ((uf (by decide) (by decide) (by decide)).trans radix)
      (by simp [u,b,a,NatState.put]) (by simp [u,b,NatState.put]) (by simp [u,NatState.put]) old
    let d:=v.put 50 (v.mem 54)
    have df {j : ℕ} (ne : j≠50) : d.mem j=v.mem j := by simp [d,NatState.put,Function.update_of_ne ne]
    have setR : BEval R (.set 50 (reg 54)) v 1 d := .set ⟨Or.inl (by decide),optFits _ v 54 vr (by omega)⟩
    have all : BEval R chooseName s (1+(1+(1+(1+(n+1))))) d := Executes.yes (a:=cell 59 0) (b:=(3 : Expr)) (s:=s) ⟨rd0,cmp⟩
      (by change s.mem (s.mem 59+0)<3;simpa [cursor,r0] using tagLt) (.seq set0 (.seq set1 (.seq set2 (.seq act setR))))
    obtain ⟨valid',member,_,_,pop,_⟩ := ordered_signature_name_interning t k good
    have memName : (intern t k).1∈Names (intern t k).2 := List.mem_map.mpr ⟨_,member,rfl⟩
    have idx := List.mem_range.mp (valid'.2.2.mem_iff.mp memName)
    refine ⟨_,w,d,by omega,by change _≤1120*(logBound N)^2;omega,all,vi,vo,(df (by decide)).trans v6,(df (by decide)).trans v56,by change (intern t k).1<R;omega,
      optTransport _ v d 54 50 vr le_rfl (by simp [d,NatState.put]) (fun j hj _ => df (by omega)),valid',pop,?_,?_⟩
    · intro j inTree early
      change j∈optional d 50 (intern t k).2 at inTree
      have ptr : d.mem 50=v.mem 54 := by simp [d,NatState.put]
      have fromNew := sameRoots _ v d 54 50 vr ptr (fun _ lo _=>df (by omega))
      have fromOld := sameRoots t s u 50 50 root (uf (by decide) (by decide) (by decide))
        (fun _ lo _=>uf (by omega) (by omega) (by omega))
      exact fromOld ▸ oldNodes j (fromNew ▸ inTree) early
    · intro j nr range
      simp only [chooseRegs,Finset.mem_insert,not_or] at nr
      have nz (i : ℕ) (included : i∈internRegs) : j≠i := by intro eq;exact nr.2 (eq ▸ included)
      exact (df nr.1).trans ((vf j nr.2 range).trans (uf (nz 7 (by decide)) (nz 8 (by decide)) (nz 9 (by decide))))
private theorem replaceSlot (width : ℕ→ℕ) (x : Item) (id : ℕ) {m : ℕ→ℕ} {q : ℕ}
    (old : wordsAt m q (descriptor width x)) :
    wordsAt (Function.update m (q+5) id) q (filled width x id) := by
  intro i hi
  have length : (filled width x id).length=6 := by simp [filled,recLen]
  rw [length] at hi
  by_cases end' : i=5
  · subst i;rw [Function.update_self]
    cases x with | keep => rfl | make k => cases k <;> rfl
  · have j : i<5 := by omega
    rw [Function.update_of_ne (by omega : q+i≠q+5),old i (by rw [recLen];omega)]
    cases x with
    | keep => interval_cases i <;> rfl
    | make k => cases k <;> interval_cases i <;> rfl
private theorem finishStep {R q id} (width : ℕ→ℕ) (x : Item) (s : NatState) (cursor : s.mem 59=q) (out : s.mem 56=id)
    (lo : 128 ≤ q) (cap : q+6<R) (fits : id<R) (old : wordsAt s.mem q (descriptor width x)) :
    ∃ d : NatState,BEval R finish s 2 d ∧ d.input=s.input ∧ d.output=s.output ∧ d.mem 59=q+6 ∧ wordsAt d.mem q (filled width x id) ∧
      ∀j,j≠59 → j≠q+5 → d.mem j=s.mem j := by
  let v:=s.put (q+5) id
  let d:=v.put 59 (q+6)
  have vf {j : ℕ} (hj : j≠q+5) : v.mem j=s.mem j := by simp [v,NatState.put,Function.update_of_ne hj]
  have df {j : ℕ} (hj : j≠59) : d.mem j=v.mem j := by simp [d,NatState.put,Function.update_of_ne hj]
  have v59:=(vf (by omega : 59≠q+5)).trans cursor
  have store : BEval R (.store (pointer 59 5) (reg 56)) s 1 v := by
    have act : BEval R (.store (pointer 59 5) (reg 56)) s 1 _ :=
      .store ⟨regVal (by decide) (by omega),by change 5<R;omega⟩ (Or.inr (by change 128 ≤ s.mem 59+5;omega)) (regVal (by decide) (by omega))
    simpa [v,pointer,Expr.eval,Op.nat,cursor,out] using act
  have advance : BEval R (.set 59 (reg 59+6)) v 1 d := by
    change BEval _ _ _ _ (v.put 59 (q+6));rw [←v59];exact .set ⟨regVal (by decide) (by omega),by change 6<R;omega⟩
  refine ⟨d,.seq store advance,rfl,rfl,by simp [d,NatState.put],?_,fun j h1 h2 => (df h1).trans (vf h2)⟩
  exact arrChange (m:=v.mem) (replaceSlot width x id old) (fun j hj _ => df (by omega))

private theorem runBatch {R B N} (width : ℕ→ℕ) (xs : List Item) (top q : ℕ) (t : Table) (s : NatState)
    (safe : B^3<R) (bf : B<R) (big : 128 ≤ top) (space : top+wordCharge N*xs.length<q) (cap : q+6*xs.length<R)
    (cnt : count t+xs.length≤N) (small : N+1<R) (good : valid t) (keys : ∀x∈xs,ready B x) (radix : s.mem 1=B)
    (free : s.mem 6=top) (cursor : s.mem 59=q) (end' : s.mem 60=q+6*xs.length)
    (root : optionPlaced B R top s 50 t) (rows : wordsAt s.mem q (records width xs)) :
    ∃ (cost words : ℕ) (d : NatState),cost ≤ stepCharge N*xs.length+1 ∧ words≤wordCharge N*xs.length ∧ BEval R fill s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ d.mem 59=q+6*xs.length ∧
      optionPlaced B R (top+words) d 50 (pack t xs).2 ∧ valid (pack t xs).2 ∧ wordsAt d.mem q (named width t xs) ∧
      (∀j,j∈optional d 50 (pack t xs).2 → j < top → j∈optional s 50 t) ∧
      ∀ j,j∉fillRegs → (j<top ∨ top+words≤j) → (j<q ∨ q+6*xs.length≤j) → d.mem j=s.mem j := by
  induction xs generalizing top q t s with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at *
    refine ⟨1,0,s,by decide,le_rfl,Executes.stop (a:=reg 59) (b:=reg 60) (s:=s)
      ⟨regVal (by decide) (by omega),regVal (by decide) (by omega)⟩ (by change s.mem 60 ≤ s.mem 59;omega),
      rfl,rfl,by simpa only [Nat.add_zero] using free,cursor,by simpa only [Nat.add_zero,pack] using root,good,?_,(fun _ hj _=>hj),fun _ _ _ _ => rfl⟩
    intro i hi;change i<0 at hi;omega
  | cons x xs ih =>
    simp only [List.length_cons,Nat.mul_succ] at space cap cnt end' ⊢
    obtain ⟨head,tail⟩:=arrCat.mp (show wordsAt s.mem q (descriptor width x++records width xs) from rows)
    rw [recLen] at tail
    let a:=NumericParsePass.put t x
    obtain ⟨m,h,u,mt,ht,act,ui,uo,u6,u56,fit,ur,ug,pop,fromName,uf⟩:=next R B top q N width t x s safe bf big (by omega) (by omega) (by omega) small
      good (keys x (by simp)) radix free cursor root head
    have u59 := (uf 59 (by decide) (Or.inl (by omega))).trans cursor
    have u60 := (uf 60 (by decide) (Or.inl (by omega))).trans end'
    have uh := arrChange head (m':=u.mem) (fun j hj _ => uf j (chooseLow (by omega)) (Or.inr (by omega)))
    obtain ⟨v,write,vi,vo,v59,updated,vf⟩:=finishStep width x u u59 u56 (by omega) (by omega) fit uh
    have v6 : v.mem 6=top+h := (vf 6 (by decide) (by omega)).trans u6
    have v1 := (vf 1 (by decide) (by omega)).trans ((uf 1 (by decide) (Or.inl (by omega))).trans radix)
    have v60 : v.mem 60=q+6+6*xs.length := (vf 60 (by decide) (by omega)).trans (u60.trans (by omega))
    have vr : optionPlaced B R (top+h) v 50 a.2 := optTransport _ u v 50 50 ur le_rfl (vf 50 (by decide) (by omega))
      (fun j hj lt => vf j (by omega) (by omega))
    have remaining := arrChange tail (m':=v.mem) (fun j lo _ => (vf j (by omega) (by omega)).trans (uf j (chooseLow (by omega)) (Or.inr (by omega))))
    obtain ⟨n,k,d,nt,kt,run,di,do',d6,d59,dr,dg,data,fromTail,df⟩:=ih (top+h) (q+6) a.2 v (by omega) (by omega) (by omega) (by dsimp [a];omega)
      ug (fun z hz => keys z (List.mem_cons_of_mem _ hz)) v1 v6 v59 v60 vr remaining
    have total : top+h+k=top+(h+k) := by omega
    change optionPlaced _ _ _ d 50 (pack t (x::xs)).2 at dr
    change valid (pack t (x::xs)).2 at dg
    have step : 1+(m+2) ≤ stepCharge N := by unfold stepCharge;omega
    refine ⟨_,h+k,d,by omega,by omega,Executes.more (a:=reg 59) (b:=reg 60) (s:=s)
      ⟨regVal (by decide) (by omega),regVal (by decide) (by omega)⟩ (by change s.mem 59<s.mem 60;omega) (.seq act write) run,
      di.trans (vi.trans ui),do'.trans (vo.trans uo),d6.trans total,d59.trans (by omega),total ▸ dr,dg,?_,?_,?_⟩
    · change wordsAt d.mem q (filled width x a.1++named width a.2 xs);apply arrCat.mpr
      have len : (filled width x a.1).length=6 := by simp [filled,recLen]
      rw [len]
      exact ⟨arrChange updated (fun j lo lt => df j (fillLow (by omega)) (Or.inr (by omega)) (Or.inl (by omega))),data⟩
    · intro j hj early
      have back := fromTail j hj (by omega)
      have ptr : v.mem 50=u.mem 50 := vf 50 (by decide) (by omega)
      have eq := sameRoots a.2 u v 50 50 ur ptr (fun j lo hi=>vf j (by omega) (by omega))
      exact fromName j (eq ▸ back) early
    · intro j nr rg outside
      have ne : j≠59 := by intro eq;subst j;exact nr (by decide)
      have nc : j∉chooseRegs := by
        simp only [fillRegs,chooseRegs,Finset.mem_insert,not_or] at nr ⊢;tauto
      exact (df j nr (by omega) (by omega)).trans ((vf j ne (by omega)).trans (uf j nc (by omega)))

private theorem fillRoom : fill.room := by
  have create : makeName.room :=
    ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,native_persistent_signature_intern.1.2,by decide,by decide⟩
  have choice : chooseName.room := ⟨⟨by decide,by decide⟩,create,by decide,by decide⟩
  exact ⟨⟨by decide,by decide⟩,choice,⟨by decide,by decide⟩,by decide,by decide⟩

theorem solution : NativeNumericBatchProvenance.Spec := by
  refine ⟨?_,fillRoom⟩
  intro R B top q width t xs s N safe bf big space cap small good ready radix free cursor end' root rec
  exact runBatch width xs top q t s safe bf big space cap le_rfl small good ready radix free cursor end' root rec

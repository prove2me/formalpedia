-- Prove2me | solution 1 for DynApproxIdx.Main.native_intern_signature_with_source_provenance
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:25:38.182769+00:00
-- url     : https://prove2.me/submissions/bcb0fd0e-aad7-445b-b9cb-4422ebf12910

import Definitions.hex_76.hex_31.Def_DynApproxIdx_Main_NativeInternWithProvenance
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
import Theorems.hex_be.hex_ac.Thm_DynApproxIdx_Main_native_splice_source_provenance
import Theorems.hex_69.hex_fc.Thm_DynApproxIdx_Main_native_deterministic_execution
import Theorems.hex_4c.hex_3c.Thm_DynApproxIdx_Main_native_ordered_sequence_splice
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.SignatureProvenance (optional roots)
set_option maxHeartbeats 4200000


namespace ProvenanceInternArena
private theorem transferRead {p R} {m m' : ℕ → ℕ} (same : ∀ i, i<p → m' i=m i)
    (e : Expr) (ok : SafeRead p m e) (small : e.small R m) :
    e.eval m'=e.eval m ∧ SafeRead p m' e ∧ e.small R m' := by
  induction e with
  | lit => exact ⟨rfl,trivial,small⟩
  | reg r => exact ⟨same _ ok,ok,small.1,by simpa [same _ ok] using small.2⟩
  | load a ih =>
    obtain ⟨eq,read,fit⟩ := ih ok.1 small.1
    exact ⟨by simp [Expr.eval,eq,same _ ok.2],⟨read,eq ▸ ok.2⟩,fit,eq ▸ small.2.1,by simpa [eq,same _ ok.2] using small.2.2⟩
  | bin op a b ia ib =>
    have ⟨eq,ra,sa⟩ := ia ok.1 small.1
    have ⟨eb,rb,sb⟩ := ib ok.2 small.2
    exact ⟨by simp [Expr.eval,eq,eb],⟨ra,rb⟩,sa,sb⟩
private theorem fresh_cons (m : ℕ → ℕ) (p x : ℕ) (xs : List ℕ) (i : ℕ) :
    extend (Function.update m p x) (p+1) xs i=extend m p (x::xs) i := by
  by_cases small : i<p
  · simp [extend,show ¬ (p≤ i) by omega,show ¬ (p+1≤ i) by omega,Function.update_of_ne (by omega : i≠p)]
  by_cases eq : i=p
  · subst i;simp [extend]
  obtain ⟨d,rfl⟩ : ∃ d,i=p+1+d := ⟨i-(p+1),by omega⟩
  simp [extend,show p+1+d-p= d+1 by omega,Function.update_of_ne (by omega : p+1+d≠p)];omega
private theorem emit_run (R p dst j : ℕ) (ls : List Expr) (s : NatState)
    (dstSmall : dst<64) (base : s.mem dst=p) (big : 128 ≤ p) (space : p+j+ls.length<R)
    (valid : ∀ e∈ls, SafeRead p s.mem e ∧ e.small R s.mem) :
    ∃ t, BEval R (emitFields dst j ls) s ls.length t ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀ i, t.mem i=extend s.mem (p+j) (ls.map (Expr.eval s.mem)) i := by
  induction ls generalizing s j with
  | nil => exact ⟨s,.skip _,rfl,rfl,fun i => by simp [extend]⟩
  | cons e es ih =>
    let u := s.put (p+j) (e.eval s.mem)
    have preserve (i : ℕ) (h : i<p) : u.mem i=s.mem i := by
      simp [u,NatState.put,Function.update_of_ne (by omega : i≠p+j)]
    have get (a : Expr) (ha : a∈es) := transferRead (R:=R) preserve a
      (valid a (by simp [ha])).1 (valid a (by simp [ha])).2
    have b : u.mem dst=p := (preserve _ (by omega)).trans base
    have len : p+(j+1)+es.length < R := by simpa [Nat.add_assoc,Nat.add_comm 1] using space
    obtain ⟨v,tr,vin,vout,vm⟩ := ih (j+1) u b len (fun a ha => (get a ha).2)
    have ptr : (pointer dst j).eval s.mem=p+j := by simp [pointer,Expr.eval,Op.nat,base]
    have store : BEval R (.store (pointer dst j) e) s 1 u := by
      dsimp [u];rw [←ptr];apply Executes.store
      · exact ⟨⟨Or.inl dstSmall,by omega⟩,by change j<R;omega⟩
      · exact Or.inr (by rw [ptr];omega)
      · exact (valid _ (by simp)).2
    have run : BEval R (emitFields dst j (e::es)) s (1+es.length) v := .seq store tr
    refine ⟨v,by simpa [Nat.add_comm] using run,vin,vout,?_⟩
    intro i
    have ms : es.map (Expr.eval u.mem) = es.map (Expr.eval s.mem) :=
      List.map_congr_left (fun a ha => (get a ha).1)
    rw [vm,ms,show p+(j+1)=p+j+1 by omega]
    exact fresh_cons _ _ _ _ _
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
private theorem nodes_fit {B R top m p} (t : Bin) (h : placed B R top m p t) : below B t.raw.last := by
  induction t generalizing p with
  | tip k n => exact h.2.2.2.1
  | fork d a b ia ib => exact ib h.2.2.2.2
theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
theorem usable {B R top m p} (t : Bin) (h : placed B R top m p t) (fit : top≤R) :
    stored B R m p t.raw := by
  induction t generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,fitK,val⟩ := h
    exact ⟨lo,by omega,row 0,row 1,val,row 2,row 3,row 4,fitK⟩
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := h
    exact ⟨lo,by omega,row 0,row 1,row 2,row 3,row 4,nodes_fit a ha,ia ha,ib hb⟩
theorem leaf_run (R B top n : ℕ) (k : Key) (s : NatState) (big : 128 ≤ top)
    (space : top+13<R) (nf : n+1<R) (bf : B<R) (kb : below B k)
    (dst : s.mem 6=top) (tag : s.mem 7=(parts k).1) (arg : s.mem 8=(parts k).2.1)
    (arg2 : s.mem 9=(parts k).2.2) (name : s.mem 10=n) : Built B R top leafCmd s (.tip k n) := by
  obtain ⟨ft,fa,fb⟩ := kb
  have regOK (i : ℕ) (lo : i<64) (bound : s.mem i<R) : SafeRead top s.mem (reg i) ∧ (reg i).small R s.mem :=
    ⟨by change i<top;omega,Or.inl lo,bound⟩
  have valid : ∀ e∈leafFields,SafeRead top s.mem e ∧ e.small R s.mem := by
    intro e h
    simp only [leafFields,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with z|z|z|z|z|z|z|z|z|z|z|z|z <;> subst e
    all_goals first | apply regOK _ (by decide) (by omega) | exact ⟨trivial,by change 0<R;omega⟩ | exact ⟨trivial,by change 1<R;omega⟩
  obtain ⟨t,run,hin,hout,write⟩ := emit_run R top 6 0 leafFields s (by decide) dst big space valid
  have values : leafFields.map (Expr.eval s.mem)=(Bin.tip k n).fields 0 0 := by
    simp [leafFields,Bin.fields,Bin.raw,Bin.height,Shape.last,Shape.entries,Expr.eval,tag,arg,arg2,name]
  simp only [Nat.add_zero,values] at write
  have len : ((Bin.tip k n).fields 0 0).length=13 := by rfl
  have row (i : Fin 13) : t.mem (top+i)=((Bin.tip k n).fields 0 0)[i.val]! := by
    have lim : i.val < ((Bin.tip k n).fields 0 0).length := by rw [len];exact i.isLt
    simp [write,extend,lim]
  have tl : t.mem (top+5)=0 := row 5
  have tr : t.mem (top+6)=0 := row 6
  refine ⟨t,run,hin,hout,⟨big,by omega,?_,⟨ft,fa,fb⟩,nf⟩,?_⟩
  · rw [tl,tr];exact row
  · intro i hi;rw [write];rcases hi with lo|hi
    · simp [extend,show ¬(top≤ i) by omega]
    · simp [extend,show top≤ i by omega,List.getElem?_eq_none (by omega : ((Bin.tip k n).fields 0 0).length ≤ i-top)]

end ProvenanceInternArena

namespace ProvenanceInternLookup
private theorem stored_head {B R m p t} (ok : stored B R m p t) : 128 ≤ p ∧ p < R := by cases t <;> exact ⟨ok.1,ok.2.1⟩
private theorem preserve_store {B R : ℕ} (a : Shape) {m m' : ℕ → ℕ} {p : ℕ}
    (storedOld : stored B R m p a) (agree : ∀ i, 128 ≤ i → m' i=m i) : stored B R m' p a := by
  induction a generalizing p with
  | leaf k n =>
    rcases storedOld with ⟨base,room,ord,val,fit,t,x,y,bound⟩
    simp only [stored,agree _ base,agree (p+1) (by omega),agree (p+2) (by omega),agree (p+3) (by omega),agree (p+4) (by omega)]
    exact ⟨base,room,ord,val,fit,t,x,y,bound⟩
  | fork a b ia ib =>
    rcases storedOld with ⟨base,room,ord,pop,t,x,y,bound,ls,rs⟩
    simp only [stored,agree _ base,agree (p+1) (by omega),agree (p+2) (by omega),agree (p+3) (by omega),agree (p+4) (by omega),agree (p+5) (by omega),agree (p+6) (by omega)]
    exact ⟨base,room,ord,pop,t,x,y,bound,ia ls,ib rs⟩
def Saved (s t : NatState) := s.input=t.input ∧ s.output=t.output ∧ ∀ i, i≠0 → i≠3 → i≠4 → i≠5 → t.mem i=s.mem i
private theorem save_refl (s : NatState) : Saved s s := ⟨rfl,rfl,by simp⟩
private theorem save_cat {s t u : NatState} (a : Saved s t) (b : Saved t u) : Saved s u :=
  ⟨a.1.trans b.1,a.2.1.trans b.2.1,fun i h j k l => (b.2.2 i h j k l).trans (a.2.2 i h j k l)⟩
private theorem save_write (s : NatState) (x v : ℕ) (loc : x=0 ∨ x=3 ∨ x=4 ∨ x=5) : Saved s (s.put x v) := by
  refine ⟨rfl,rfl,?_⟩;intro i n a b c
  simp [NatState.put,Function.update_of_ne (by omega : i≠x)]
private theorem field_ok (s : NatState) {i R p : ℕ} (pr : s.mem 0=p) (big : 128 ≤ p) (pf : p < R) (off : i < R)
    (value : s.mem (p+i)<R) : (field i).small R s.mem := by
  simp [field,Expr.small,Expr.eval,Op.nat,Outside,pr];omega
private theorem label_ok (s : NatState) {R B p : ℕ} (k : Key) (pr : s.mem 0=p) (big : 128 ≤ p) (pf : p < R)
    (base : s.mem 1=B) (rb : B < R) (val : ∀ i : Fin 3,s.mem (p+2+i)=[(parts k).1,(parts k).2.1,(parts k).2.2][i])
    (small : below B k) : label.small R s.mem ∧ label.eval s.mem=number B k := by
  have t := val 0;have u := val 1;have v := val 2
  change s.mem (p+2+0)=_ at t;change s.mem (p+2+1)=_ at u;change s.mem (p+2+2)=_ at v
  simp at t u v
  have smalls := small
  unfold below at smalls
  have t' := field_ok s (i:=2) pr big pf (by omega) (by rw [t];omega)
  have u' := field_ok s (i:=3) pr big pf (by omega) (by rw [u];omega)
  have v' := field_ok s (i:=4) pr big pf (by omega) (by rw [v];omega)
  constructor
  · exact ⟨⟨⟨⟨t',by simp [Expr.small,Outside,base,rb]⟩,u'⟩,by simp [Expr.small,Outside,base,rb]⟩,v'⟩
  · simp [label,field,Expr.eval,Op.nat,pr,base,t,u,v,number]
private theorem fields3 (s : NatState) (k : Key) (p : ℕ) (t : s.mem (p+2)=(parts k).1)
    (x : s.mem (p+3)=(parts k).2.1) (y : s.mem (p+4)=(parts k).2.2) :
    ∀ i : Fin 3,s.mem (p+2+i)=[(parts k).1,(parts k).2.1,(parts k).2.2][i] := by
  intro i;fin_cases i <;> simp_all
private theorem numeral_lt (B : ℕ) (k : Key) (h : below B k) : number B k < B^3 := by
  obtain ⟨a,b,c⟩ := h
  have helper (a b : ℕ) (le : a < B) (lt : b < B) : a*B+b < B^2 :=
    calc a*B+b < a*B+B := by omega
         _ = (a+1)*B := by ring
         _ ≤ B^2 := by rw [pow_two];gcongr;omega
  have small := helper _ _ a b
  dsimp only [number]
  calc _ < ((parts k).1*B+(parts k).2.1)*B+B := by omega
       _ = ((parts k).1*B+(parts k).2.1+1)*B := by ring
       _ ≤ B^3 := by rw [pow_succ];gcongr;omega
private theorem setting {s : NatState} {r R v : ℕ} {e : Expr} (fit : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by
  rw [←eq];exact .set fit
private theorem preserve_big {s t : NatState} (frame : Saved s t) : ∀ i, 128 ≤ i → t.mem i=s.mem i :=
  fun i big => frame.2.2 i (by omega) (by omega) (by omega) (by omega)
private theorem trace_path (B R : ℕ) (k : Key) (safe : B^3 < R) (bf : B<R) (rk : below B k)
    (t : Shape) (s : NatState) (p offset : ℕ) (heap : stored B R s.mem p t)
    (pr : s.mem 0=p) (base : s.mem 1=B) (query : s.mem 2=number B k)
    (rank : s.mem 3=offset) (live : s.mem 5=1) (fit : offset+t.entries.length+1<R) :
    let z := route B k t
    ∃ n out, BEval R path s n out ∧ n ≤ 12*z.2.2+1 ∧ Saved s out ∧ out.mem 3=offset+z.1 ∧ out.mem 4=nameWord z.2.1 := by
  induction t generalizing s p offset with
  | leaf key name =>
    obtain ⟨big,pf,tag,val,nb,t,x,y,kb⟩ := heap
    have ⟨sm,lab⟩ := label_ok s key pr big pf base bf (fields3 s key p t x y) kb
    have sq : (reg 2).small R s.mem := by simp [Expr.small,Outside,query];exact (numeral_lt _ _ rk).trans safe
    have sf := field_ok s (i:=0) pr big pf (by omega) (by simp [tag];omega)
    have leaf : (field 0).eval s.mem=0 := by simp [field,Expr.eval,Op.nat,pr,tag]
    have exit (u : NatState) (u0 : u.mem 5=0) : BEval R path u 1 u :=
      Executes.stop (by simp [Expr.small,Outside,u0];omega) (by simp [Expr.eval,u0])
    have flag : (Expr.lit 0).small R s.mem ∧ (reg 5).small R s.mem := by simp [Expr.small,Outside,live];omega
    have gt : (Expr.lit 0).eval s.mem < (reg 5).eval s.mem := by simp [Expr.eval,live]
    have outer : (Expr.lit 0).small R s.mem ∧ (field 0).small R s.mem := ⟨by change 0<R;omega,sf⟩
    have branch : (field 0).eval s.mem ≤ (Expr.lit 0).eval s.mem := by simp [leaf,Expr.eval]
    have finish (u : NatState) {n : ℕ} (prefixRun : BEval R terminal s n u) (done : u.mem 5=0) :
        BEval R path s (1+(1+n)+1) u := .more flag gt (.no outer branch prefixRun) (exit u done)
    let stop (u : NatState) := u.put 5 0
    have zero (u : NatState) : BEval R (.set 5 0) u 1 (stop u) := .set (by change 0<R;omega)
    by_cases small : number B key < number B k
    · let u := s.put 3 (offset+1)
      let v := u.put 4 0
      have inc : BEval R (.set 3 (reg 3+1)) s 1 u := by
        have h : (reg 3+1).small R s.mem := by simp [Expr.small,Outside,rank];omega
        simpa [Expr.eval,Op.nat,rank,u] using (Executes.set (testOK:=fun s a b => a.small R s.mem ∧ b.small R s.mem) (readOK:=fun x => x<R) (check:=fun s e => e.small R s.mem) (r:=3) h)
      have found : BEval R (.set 4 0) u 1 v := .set (by change 0<R;omega)
      have r : BEval R terminal s (1+(1+1)+1) (stop v) :=
        .seq (.yes ⟨sm,sq⟩ (by simp [lab,Expr.eval,query,small]) (.seq inc found)) (zero v)
      refine ⟨_,_,finish _ r (by simp [stop,NatState.put]),by simp [route,small],?_,?_,?_⟩
      · exact save_cat (save_write s 3 _ (by simp)) (save_cat (save_write u 4 _ (by simp)) (save_write v 5 _ (by simp)))
      · simp [stop,v,u,NatState.put,route,small]
      · simp [stop,v,NatState.put,route,small,nameWord]
    · have ge : (reg 2).eval s.mem ≤ label.eval s.mem := by simp [lab,Expr.eval,query];omega
      by_cases more : number B k < number B key
      · let v := s.put 4 0
        have found : BEval R (.set 4 0) s 1 v := .set (by change 0<R;omega)
        have r : BEval R terminal s (1+(1+1)+1) (stop v) :=
          .seq (.no ⟨sm,sq⟩ ge (.yes ⟨sq,sm⟩ (by simp [lab,Expr.eval,query,more]) found)) (zero v)
        refine ⟨_,_,finish _ r (by simp [stop,NatState.put]),by simp [route,small,more],save_cat (save_write s 4 _ (by simp)) (save_write v 5 _ (by simp)),?_,?_⟩
        · simp [stop,v,NatState.put,route,small,more,rank]
        · simp [stop,v,NatState.put,route,small,more,nameWord]
      · let v := s.put 4 (name+1)
        have sf1 := field_ok s (i:=1) pr big pf (by omega) (by rw [val];omega)
        have h : (field 1+1).small R s.mem := ⟨sf1,by change 1<R;omega⟩
        have found : BEval R (.set 4 (field 1+1)) s 1 v := by
          simpa [field,Expr.eval,Op.nat,pr,val,v] using (Executes.set (testOK:=fun s a b => a.small R s.mem ∧ b.small R s.mem) (readOK:=fun x => x<R) (check:=fun s e => e.small R s.mem) (r:=4) h)
        have r : BEval R terminal s (1+(1+1)+1) (stop v) :=
          .seq (.no ⟨sm,sq⟩ ge (.no ⟨sq,sm⟩ (by simp [lab,Expr.eval,query];omega) found)) (zero v)
        refine ⟨_,_,finish _ r (by simp [stop,NatState.put]),by simp [route,small,more],save_cat (save_write s 4 _ (by simp)) (save_write v 5 _ (by simp)),?_,?_⟩
        · simp [stop,v,NatState.put,route,small,more,rank]
        · simp [stop,v,NatState.put,route,small,more,nameWord]
  | fork a b ia ib =>
    obtain ⟨big,pf,tag,pop,t,x,y,kb,ls,rs⟩ := heap
    have ⟨sm,lab⟩ := label_ok s a.last pr big pf base bf (fields3 s a.last p t x y) kb
    have sq : (reg 2).small R s.mem := by simp [Expr.small,Outside,query];exact (numeral_lt _ _ rk).trans safe
    have sf := field_ok s (i:=0) pr big pf (by omega) (by simp [tag];omega)
    have flag : (Expr.lit 0).small R s.mem ∧ (reg 5).small R s.mem := by simp [Expr.small,Outside,live];omega
    have gt : (Expr.lit 0).eval s.mem < (reg 5).eval s.mem := by simp [Expr.eval,live]
    have outer : (Expr.lit 0).small R s.mem ∧ (field 0).small R s.mem := ⟨by change 0<R;omega,sf⟩
    have forked : (Expr.lit 0).eval s.mem < (field 0).eval s.mem := by simp [field,Expr.eval,Op.nat,pr,tag]
    simp only [Shape.entries,List.length_append] at fit
    by_cases small : number B a.last < number B k
    · let u := s.put 3 (offset+a.entries.length)
      let v := u.put 0 (s.mem (p+6))
      have save1 := save_write s 3 (offset+a.entries.length) (by simp)
      have save := save_cat save1 (save_write u 0 (s.mem (p+6)) (by simp))
      change Saved s v at save
      have use := stored_head rs
      have inrow := field_ok s (i:=1) pr big pf (by omega) (by rw [pop];omega)
      have inc : BEval R (.set 3 (reg 3+field 1)) s 1 u := setting
        ⟨by simp [Expr.small,Outside,rank];omega,inrow⟩ (by simp [field,Expr.eval,Op.nat,pr,pop,rank])
      have vheap := preserve_store b rs (preserve_big save)
      have au : u.mem 0=p := by simp [u,NatState.put,pr]
      have uf : u.mem (p+6)=s.mem (p+6) := preserve_big save1 _ (by omega)
      have right : BEval R (.set 0 (field 6)) u 1 v := setting
        (field_ok u (i:=6) au big pf (by omega) (uf ▸ use.2)) (by simp [field,Expr.eval,Op.nat,au,uf])
      obtain ⟨n,out,hr,cost,frame,result,found⟩ := ib v (s.mem (p+6)) (offset+a.entries.length) vheap
        (by simp [v,NatState.put]) (by simp [v,u,NatState.put,base]) (by simp [v,u,NatState.put,query])
        (by simp [v,u,NatState.put]) (by simp [v,u,NatState.put,live]) (by omega)
      have ex : BEval R path s (1+(1+(1+(1+1)))+n) out :=
        .more flag gt (.yes outer forked (.yes ⟨sm,sq⟩ (by simp [lab,Expr.eval,query,small]) (.seq inc right))) hr
      exact ⟨_,out,ex,by simp [route,small];omega,save_cat save frame,by simpa [route,small,Nat.add_assoc] using result,by simpa [route,small] using found⟩
    · let u := s.put 0 (s.mem (p+5))
      have save := save_write s 0 (s.mem (p+5)) (by simp)
      have use := stored_head ls
      have go : BEval R (.set 0 (field 5)) s 1 u := setting
        (field_ok s (i:=5) pr big pf (by omega) use.2) (by simp [field,Expr.eval,Op.nat,pr])
      obtain ⟨n,out,hr,cost,frame,result,found⟩ := ia u (s.mem (p+5)) offset (preserve_store a ls (preserve_big save))
        (by simp [u,NatState.put]) (by simp [u,NatState.put,base]) (by simp [u,NatState.put,query])
        (by simp [u,NatState.put,rank]) (by simp [u,NatState.put,live]) (by omega)
      have ex : BEval R path s (1+(1+(1+1))+n) out :=
        .more flag gt (.yes outer forked (.no ⟨sm,sq⟩ (by simp [lab,Expr.eval,query];omega) go)) hr
      exact ⟨_,out,ex,by simp [route,small];omega,save_cat save frame,by simpa [route,small] using result,by simpa [route,small] using found⟩
private theorem digit_lt (a b x y B : ℕ) (h : x<B) (j : y<B) :
    a*B+x < b*B+y ↔ a<b ∨ a=b ∧ x<y := by
  by_cases lt : a<b
  · have m := Nat.mul_le_mul_right B (show a+1 ≤ b by omega)
    rw [Nat.add_mul,Nat.one_mul] at m;omega
  by_cases lt' : b<a
  · have m := Nat.mul_le_mul_right B (show b+1 ≤ a by omega)
    rw [Nat.add_mul,Nat.one_mul] at m;omega
  have ab : a=b := by omega
  subst b;simp
private theorem key_order (B : ℕ) (x y : Key) (hx : below B x) (hy : below B y) :
    number B x < number B y ↔ digits x < digits y := by
  obtain ⟨_,x1,x2⟩ := hx
  obtain ⟨_,y1,y2⟩ := hy
  have pack := digit_lt ((parts x).1*B+(parts x).2.1) ((parts y).1*B+(parts y).2.1) _ _ B x2 y2
  have ab := digit_lt (parts x).1 (parts y).1 _ _ B x1 y1
  have ba := digit_lt (parts y).1 (parts x).1 _ _ B y1 x1
  have eq : ((parts x).1*B+(parts x).2.1=(parts y).1*B+(parts y).2.1) ↔
      (parts x).1=(parts y).1 ∧ (parts x).2.1=(parts y).2.1 := by omega
  dsimp only [number];rw [pack,ab,eq]
  cases x <;> cases y <;> simp [digits,parts,List.cons_lt_cons_iff]
private def Fits (B : ℕ) : Shape → Prop
  | .leaf k _ => below B k
  | .fork a b => Fits B a ∧ Fits B b
private theorem stored_fit {B R m p} (t : Shape) (g : stored B R m p t) : Fits B t := by
  induction t generalizing p with
  | leaf => exact g.2.2.2.2.2.2.2.2
  | fork a b ia ib => exact ⟨ia g.2.2.2.2.2.2.2.2.1,ib g.2.2.2.2.2.2.2.2.2⟩
private theorem last_fit {B} (a : Shape) (g : Fits B a) : below B a.last := by
  induction a with
  | leaf => exact g
  | fork a b ia ib => exact ib g.2
private theorem label_eq {h : ℕ} {a : Node} (g : Good orderOps h a) :
    a.measure=some (digits (layout a).last) ∧ (layout a).entries.length=a.count := by
  induction g with
  | leaf e => cases e;exact ⟨rfl,rfl⟩
  | @two h a b ga gb ia ib =>
    change b.measure.or a.measure = some (digits (layout b).last) ∧ ((layout a).entries++(layout b).entries).length=a.count+b.count
    rw [ib.1];simp [ia.2,ib.2]
  | @three h a b c ga gb gc ia ib ic =>
    change c.measure.or (b.measure.or a.measure) = some (digits (layout c).last) ∧ ((layout a).entries++((layout b).entries++(layout c).entries)).length=a.count+b.count+c.count
    rw [ic.1];simp [ia.2,ib.2,ic.2,Nat.add_assoc]
private theorem match_route {B : ℕ} (k : Key) (rk : below B k) {h : ℕ} {t : Node} (g : Good orderOps h t)
    (room : Fits B (layout t)) :
    let a := route B k (layout t)
    let b := search k t
    a.1=b.rank ∧ a.2.1=b.found ∧ a.2.2 ≤ 2*h+1 := by
  induction g with
  | leaf e =>
    obtain ⟨x,i⟩ := e
    have test := key_order B x k room rk
    have back := key_order B k x rk room
    have unique (eq : digits k=digits x) : k=x := by cases k <;> cases x <;> simp_all [digits]
    by_cases small : digits x < digits k
    · simp [tip,layout,route,search,small,test]
    · by_cases larger : digits k < digits x
      · have diff : x≠k := by rintro rfl;exact lt_irrefl _ larger
        simp [tip,layout,route,search,small,test,back,larger,diff]
      · have same := unique (le_antisymm (le_of_not_gt small) (le_of_not_gt larger))
        subst x;simp [tip,layout,route,search]
  | @two h a b ga gb ia ib =>
    have ⟨al,af,ac⟩ := ia room.1
    have ⟨bl,bf,bc⟩ := ib room.2
    obtain ⟨key,size⟩ := label_eq ga
    have test := key_order B (layout a).last k (last_fit _ room.1) rk
    by_cases e : digits (layout a).last < digits k
    · simp [layout,pair,route,search,key,e,test,not_le_of_gt e,shift,size,bl,bf];omega
    · simp [layout,pair,route,search,key,e,test,le_of_not_gt e,shift,al,af];omega
  | @three h a b c ga gb gc ia ib ic =>
    have ⟨al,af,ac⟩ := ia room.1
    have ⟨bl,bf,bc⟩ := ib room.2.1
    have ⟨cl,cf,cc⟩ := ic room.2.2
    obtain ⟨key,size⟩ := label_eq ga
    obtain ⟨key',size'⟩ := label_eq gb
    have test := key_order B (layout a).last k (last_fit _ room.1) rk
    have test' := key_order B (layout b).last k (last_fit _ room.2.1) rk
    by_cases e : digits (layout a).last < digits k
    · by_cases f : digits (layout b).last < digits k
      · simp [layout,triple,route,search,key,key',e,f,test,test',not_le_of_gt e,not_le_of_gt f,shift,size,size',cl,cf,Nat.add_assoc];omega
      · simp [layout,triple,route,search,key,key',e,f,test,test',not_le_of_gt e,le_of_not_gt f,shift,size,bl,bf];omega
    · simp [layout,triple,route,search,key,e,test,le_of_not_gt e,shift,al,af];omega

private theorem fitsOutputs (B R : ℕ) (k : Key) (m : ℕ→ℕ) (t : Shape) (p : ℕ) (heap : stored B R m p t) :
    (route B k t).1≤t.entries.length ∧ nameWord (route B k t).2.1<R := by
  induction t generalizing p with
  | leaf a n =>
    obtain ⟨_,cap,_,_,nf,_⟩:=heap
    by_cases q : number B a<number B k
    · simp [route,q,Shape.entries,nameWord];omega
    · by_cases rr : number B k<number B a
      · simp [route,q,rr,Shape.entries,nameWord];omega
      · simp [route,q,rr,Shape.entries,nameWord];omega
  | fork a b ih jh =>
    obtain ⟨_,_,_,_,_,_,_,_,left,right⟩:=heap
    have l:=ih _ left;have r:=jh _ right
    by_cases q : number B a.last<number B k
    · simp [route,q,Shape.entries];exact ⟨r.1,r.2⟩
    · simp [route,q,Shape.entries];exact ⟨by omega,l.2⟩
theorem execute {B R h} (s : NatState) (t : Node) (k : Key) (good : Good orderOps h t) (safe : B^3<R) (bf : B<R) (rk : below B k)
    (heap : stored B R s.mem (s.mem 0) (layout t)) (base : s.mem 1=B) (query : s.mem 2=number B k) (fit : t.count+1<R) :
    ∃ (cost : ℕ) (out : NatState),cost≤12*(2*h+1)+3 ∧ BEval R command s cost out ∧ Saved s out ∧
      out.mem 3=(search k t).rank ∧ out.mem 4=nameWord (search k t).found ∧ out.mem 3≤t.count ∧ out.mem 4<R := by
  let a:=s.put 3 0
  let b:=a.put 5 1
  have sa:=save_write s 3 0 (by simp)
  have sb:=save_cat sa (save_write a 5 1 (by simp))
  have hb:=preserve_store (layout t) heap (preserve_big sb)
  obtain ⟨rank,found,height⟩:=match_route k rk good (stored_fit _ heap)
  obtain ⟨n,out,trace,cost,frame,val,name⟩:=trace_path B R k safe bf rk (layout t) b (s.mem 0) 0 hb
    (by simp [b,a,NatState.put]) (by simp [b,a,NatState.put,base]) (by simp [b,a,NatState.put,query])
    (by simp [b,a,NatState.put]) (by simp [b,a,NatState.put]) (by rw [(label_eq good).2];omega)
  have exec : BEval R command s (1+(1+n)) out := .seq (show BEval R (.set 3 0) s 1 a from .set (by change 0<R;omega))
    (.seq (show BEval R (.set 5 1) a 1 b from .set (by change 1<R;omega)) trace)
  have limits:=fitsOutputs B R k s.mem (layout t) (s.mem 0) heap
  have cnt:=(label_eq good).2
  exact ⟨_,out,by omega,exec,save_cat sb frame,by rw [val,rank,Nat.zero_add],by rw [name,found],by omega,by rw [name];exact limits.2⟩
end ProvenanceInternLookup
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact ProvenanceInternArena.monotonePlaced _ p le heap
private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (ProvenanceInternArena.before _ p).2;omega
private theorem copyRoot {R B top} (s : NatState) (src dst : ℕ) (x : Table) (sh : src<64) (dh : dst<64)
    (cap : top<R) (p : optionPlaced B R top s src x) :
    ∃ d : NatState,BEval R (.set dst (reg src)) s 1 d ∧ d.input=s.input ∧ d.output=s.output ∧ optionPlaced B R top d dst x ∧
      ∀j,j≠dst → d.mem j=s.mem j := by
  let d := s.put dst (s.mem src)
  have keep (j : ℕ) (n : j≠dst) : d.mem j=s.mem j := by simp [d,NatState.put,Function.update_of_ne n]
  exact ⟨d,.set ⟨Or.inl sh,optFits x s src p cap⟩,rfl,rfl,optTransport x s d src dst p le_rfl (by simp [d,NatState.put])
    (fun j hj _ => keep j (by omega)),keep⟩
private theorem encoding (t : Node) : (encode t).raw=layout t := by
  induction t with
  | leaf e _ => cases e; rfl
  | two h n m a b ia ib => simp only [encode,Bin.raw,layout,ia,ib]
  | three h n m a b c ia ib ic => simp only [encode,Bin.raw,layout,ia,ib,ic]

private theorem labels {h t} (ok : Good orderOps h t) : (encode t).height=h ∧ (encode t).raw.entries=t.contents ∧
    (encode t).raw.entries.length=t.count := by
  induction ok with
  | leaf e => cases e; exact ⟨rfl,rfl,rfl⟩
  | @two _ a b ha hb ia ib =>
    refine ⟨congrArg Nat.succ ia.1,?_,?_⟩
    · change (encode a).raw.entries++(encode b).raw.entries=a.contents++b.contents
      rw [ia.2.1,ib.2.1]
    · change ((encode a).raw.entries++(encode b).raw.entries).length=a.count+b.count
      rw [List.length_append,ia.2.2,ib.2.2]
  | @three _ a b c ha hb hc ia ib ic =>
    refine ⟨congrArg Nat.succ ia.1,?_,?_⟩
    · change (encode a).raw.entries++((encode b).raw.entries++(encode c).raw.entries)=(a.contents++b.contents)++c.contents
      rw [ia.2.1,ib.2.1,ic.2.1,List.append_assoc]
    · change ((encode a).raw.entries++((encode b).raw.entries++(encode c).raw.entries)).length=a.count+b.count+c.count
      rw [List.length_append,List.length_append,ia.2.2,ib.2.2,ic.2.2,Nat.add_assoc]


private def queryRegs : Finset ℕ := {0,2,3,4,5}
private theorem highTree {h t} (ok : Good orderOps h t) : 2^h≤t.count := by
  induction ok with
  | leaf => exact le_rfl
  | @two h a b _ _ ha hb => change 2^(h+1)≤a.count+b.count;rw [pow_succ];omega
  | @three h a b c _ _ _ ha hb hc => change 2^(h+1)≤a.count+b.count+c.count;rw [pow_succ];omega
private theorem getLookup {B R top} (x : Table) (k : Key) (s : NatState) (safe : B^3<R) (bf : B<R) (key : below B k)
    (cap : top<R) (small : optCount x+1<R) (good : Sound orderOps x) (radix : s.mem 1=B)
    (r7 : s.mem 7=(parts k).1) (r8 : s.mem 8=(parts k).2.1) (r9 : s.mem 9=(parts k).2.2)
    (root : optionPlaced B R top s 50 x) :
    ∃ (cost : ℕ) (d : NatState),cost≤24*nameLog x+18 ∧ BEval R lookupTable s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 3=(lookup k x).rank ∧ d.mem 4=nameWord (lookup k x).found ∧ d.mem 3≤optCount x ∧ d.mem 4<R ∧
      ∀j,j∉queryRegs → d.mem j=s.mem j := by
  have k7 := key.1;have k8:=key.2.1;have k9:=key.2.2
  have one : (reg 1).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  have w7 : (reg 7).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  have w8 : (reg 8).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  have w9 : (reg 9).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  have value : keyNumber.eval s.mem=number B k := by change (s.mem 7*s.mem 1+s.mem 8)*s.mem 1+s.mem 9=_;rw [radix,r7,r8,r9];rfl
  let u:=s.put 2 (number B k)
  have uf (j : ℕ) (ne : j≠2) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne ne]
  have init : BEval R (.set 2 keyNumber) s 1 u := by
    change BEval _ _ _ _ (s.put 2 (number B k));rw [←value];exact .set ⟨⟨⟨⟨w7,one⟩,w8⟩,one⟩,w9⟩
  have p := optTransport x s u 50 50 root le_rfl (uf 50 (by decide)) (fun j hj _ => uf j (by omega))
  have test : (reg 50).small R u.mem := ⟨Or.inl (by decide),optFits x u 50 p cap⟩
  have zero : (0 : Expr).small R u.mem := by change 0<R;omega
  cases x with
  | none =>
    change u.mem 50=0 at p
    let v:=u.put 3 0
    let d:=v.put 4 0
    have fst : BEval R (.set 3 0) u 1 v := .set zero
    have snd : BEval R (.set 4 0) v 1 d := .set (by change 0<R;omega)
    have act : BEval R lookupTable s 4 d := .seq init (Executes.no (a:=(0 : Expr)) (b:=reg 50) (s:=u) ⟨zero,test⟩
      (by change u.mem 50≤0;omega) (.seq fst snd))
    refine ⟨4,d,by omega,act,rfl,rfl,?_,?_,?_,?_,?_⟩
    · change d.mem 3=0;simp [d,v,NatState.put]
    · change d.mem 4=0;simp [d,NatState.put]
    · change d.mem 3≤0;simp [d,v,NatState.put]
    · simp [d,NatState.put];omega
    · intro j nr;simp [queryRegs] at nr;simp [d,v,NatState.put,Function.update_of_ne,uf,show j≠2 by tauto,show j≠3 by tauto,show j≠4 by tauto]
  | some t =>
    have lo:=ProvenanceInternArena.before _ p
    let v:=u.put 0 (u.mem 50)
    have vf (j : ℕ) (ne : j≠0) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne ne]
    have troot : placed B R top v.mem (v.mem 0) (encode t) := by
      rw [show v.mem 0=u.mem 50 by simp [v,NatState.put]];exact ProvenanceInternArena.monotonePlaced _ p le_rfl (fun j hj _ => vf j (by omega))
    have heap :=ProvenanceInternArena.usable _ troot (by omega)
    rw [encoding] at heap
    have gt:=good t (by simp)
    obtain ⟨m,d,mt,run,fr,rank,name,rankFit,nameFit⟩:=ProvenanceInternLookup.execute v t k gt safe bf key heap
      ((vf 1 (by decide)).trans ((uf 1 (by decide)).trans radix)) ((vf 2 (by decide)).trans (by simp [u,NatState.put])) small
    have load : BEval R (.set 0 (reg 50)) u 1 v := .set test
    have testPos : 0<u.mem 50 := by omega
    have act : BEval R lookupTable s (1+(1+(1+m))) d := .seq init
      (Executes.yes (a:=(0 : Expr)) (b:=reg 50) (s:=u) ⟨zero,test⟩ testPos (.seq load run))
    have ht : t.height ≤ Nat.log 2 (t.count+2) := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr ((highTree gt).trans (by omega))
    refine ⟨_,d,by change _≤24*(Nat.log 2 (t.count+2)+1)+18;omega,act,fr.1.symm,fr.2.1.symm,rank,name,rankFit,nameFit,?_⟩
    intro j nr;simp [queryRegs] at nr
    exact (fr.2.2 j (by tauto) (by tauto) (by tauto) (by tauto)).trans ((vf j (by tauto)).trans (uf j (by tauto)))

private theorem population {B R top} (x : Table) (s : NatState) (cap : top<R) (cf : optCount x<R) (good : Sound orderOps x)
    (root : optionPlaced B R top s 50 x) : BEval R getPopulation s 2 (s.put 10 (optCount x)) := by
  have sm : (reg 50).small R s.mem := ⟨Or.inl (by decide),optFits x s 50 root cap⟩
  have zr : (0 : Expr).small R s.mem := by change 0<R;omega
  cases x with
  | none =>
    change s.mem 50=0 at root
    exact Executes.no (a:=(0 : Expr)) (b:=reg 50) (s:=s) ⟨zr,sm⟩ (by change s.mem 50≤0;omega) (.set zr)
  | some t =>
    have bounds:=ProvenanceInternArena.before _ root
    have count:=(labels (good t (by simp))).2.2
    have load (a : Bin) (p : placed B R top s.mem (s.mem 50) a) : s.mem (s.mem 50+12)=a.raw.entries.length := by
      cases a <;> exact p.2.2.1 12
    have val := (load _ root).trans count
    change t.count<R at cf
    have ec : (cell 50 12).small R s.mem := ⟨⟨⟨Or.inl (by decide),by omega⟩,by change 12<R;omega⟩,
      Or.inr (by change 128 ≤ s.mem 50+12;omega),by change s.mem (s.mem 50+12)<R;omega⟩
    change BEval _ _ _ _ (s.put 10 t.count)
    rw [←val];exact Executes.yes (a:=(0 : Expr)) (b:=reg 50) (s:=s) ⟨zr,sm⟩ (by change 0<s.mem 50;omega) (.set ec)
private def freshRegs : Finset ℕ := insert 10 (insert 51 (insert 52 (insert 53 (insert 56 spliceRegisters))))
private theorem fresh {R B top} (x : Table) (k : Key) (s : NatState) (rank : ℕ) (bf : B<R) (key : below B k) (big : 128 ≤ top)
    (cap : top+1120*(nameLog x)^2<R) (small : optCount x+1<R) (good : Sound orderOps x) (free : s.mem 6=top) (r3 : s.mem 3=rank)
    (rankFit : rank<R) (r7 : s.mem 7=(parts k).1) (r8 : s.mem 8=(parts k).2.1) (r9 : s.mem 9=(parts k).2.2)
    (root : optionPlaced B R top s 50 x) :
    let leaf:=some (tip orderOps (k,optCount x))
    ∃ (cost words : ℕ) (d : NatState),cost≤1700*(nameLog x)^2+20 ∧ words≤1100*(nameLog x)^2+13 ∧ BEval R internFresh s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ d.mem 56=optCount x ∧
      optionPlaced B R (top+words) d 54 (splice orderOps x rank 0 leaf) ∧ Sound orderOps (splice orderOps x rank 0 leaf) ∧
      (∀j,j∈optional d 54 (splice orderOps x rank 0 leaf) → j < top → j∈optional s 50 x) ∧
      ∀j,j∉freshRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  let n:=optCount x
  let leaf : Table:=some (tip orderOps (k,n))
  have nz : 1≤nameLog x := by unfold nameLog;omega
  have sq : 1≤(nameLog x)^2 := by nlinarith
  let a:=s.put 10 n
  have af (j : ℕ) (h : j≠10) : a.mem j=s.mem j := by simp [a,NatState.put,Function.update_of_ne h]
  have count : BEval R getPopulation s 2 a := population x s (by omega) (by omega) good root
  have a10 : a.mem 10=n := by simp [a,NatState.put]
  obtain ⟨u,alloc,ui,uo,pl,uf⟩ := ProvenanceInternArena.leaf_run R B top n k a big (by omega) small bf key
    ((af 6 (by decide)).trans free) ((af 7 (by decide)).trans r7) ((af 8 (by decide)).trans r8) ((af 9 (by decide)).trans r9) a10
  have u6 := (uf 6 (Or.inl (by omega))).trans ((af 6 (by decide)).trans free)
  have u3 := (uf 3 (Or.inl (by omega))).trans ((af 3 (by decide)).trans r3)
  have u10 := (uf 10 (Or.inl (by omega))).trans a10
  let b:=u.put 51 top
  let c:=b.put 6 (top+13)
  let e:=c.put 56 n
  let f:=e.put 52 rank
  let g:=f.put 53 0
  have b6 : b.mem 6=top := by simp [b,NatState.put,u6]
  have c10 : c.mem 10=n := by simp [c,b,NatState.put,u10]
  have e3 : e.mem 3=rank := by simp [e,c,b,NatState.put,u3]
  have tail (j : ℕ) (j51 : j≠51) (j6 : j≠6) (j56 : j≠56) (j52 : j≠52) (j53 : j≠53) : g.mem j=u.mem j := by
    simp [g,f,e,c,b,NatState.put,Function.update_of_ne,j51,j6,j56,j52,j53]
  have g51 : g.mem 51=top := by simp [g,f,e,c,b,NatState.put]
  have g6 : g.mem 6=top+13 := by simp [g,f,e,c,NatState.put]
  have g56 : g.mem 56=n := by simp [g,f,e,NatState.put]
  have g52 : g.mem 52=rank := by simp [g,f,NatState.put]
  have g53 : g.mem 53=0 := by simp [g,NatState.put]
  have move1 : BEval R (.set 51 (reg 6)) u 1 b := by change BEval _ _ _ _ (u.put 51 top);rw [←u6];exact .set ⟨Or.inl (by decide),by omega⟩
  have move2 : BEval R (.set 6 (reg 6+13)) b 1 c := by change BEval _ _ _ _ (b.put 6 (top+13));rw [←b6];exact .set ⟨⟨Or.inl (by decide),by omega⟩,by change 13<R;omega⟩
  have move3 : BEval R (.set 56 (reg 10)) c 1 e := by change BEval _ _ _ _ (c.put 56 n);rw [←c10];exact .set ⟨Or.inl (by decide),by change optCount x+1<R at small;dsimp [n] at c10;omega⟩
  have move4 : BEval R (.set 52 (reg 3)) e 1 f := by change BEval _ _ _ _ (e.put 52 rank);rw [←e3];exact .set ⟨Or.inl (by decide),by omega⟩
  have move5 : BEval R (.set 53 0) f 1 g := .set (by change 0<R;omega)
  have heap (j : ℕ) (hj : 128 ≤ j) (_ : j<top+13) : g.mem j=u.mem j := tail j (by omega) (by omega) (by omega) (by omega) (by omega)
  have newRoot : optionPlaced B R (top+13) g 51 leaf := by
    change placed _ _ _ _ (g.mem 51) (Bin.tip k n);rw [g51];exact ProvenanceInternArena.monotonePlaced _ pl le_rfl heap
  have oldRoot : optionPlaced B R (top+13) g 50 x := optTransport _ s g 50 50 root (by omega)
    ((tail 50 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((uf 50 (Or.inl (by omega))).trans (af 50 (by decide))))
    (fun j hj lt => (heap j hj (by omega)).trans ((uf j (Or.inl lt)).trans (af j (by omega))))
  have soundLeaf : Sound orderOps leaf := by intro tr mem;change tr∈some (tip orderOps (k,n)) at mem;obtain rfl:=Option.mem_some_iff.mp mem;exact Good.leaf _
  have lim:=native_ordered_sequence_splice.2 x leaf rank 0 good soundLeaf
  change spliceWords x leaf rank 0≤1100*(nameLog x)^2 ∧ spliceTicks x leaf rank 0≤1700*(nameLog x)^2 at lim
  obtain ⟨m,w,d,mt,wt,act,di,do',d6,dRoot,dg,_,df⟩ := native_ordered_sequence_splice.1.1 R B (top+13) rank 0 x leaf g bf
    (by omega) (by omega) small rankFit (by omega) good soundLeaf g6 g52 g53 oldRoot newRoot
  obtain ⟨probe,added,out,_,_,proof,_,_,_,_,origins,_⟩:=native_splice_source_provenance
    R B (top+13) rank 0 x leaf g bf (by omega) (by omega) small rankFit (by omega) good soundLeaf
    g6 g52 g53 oldRoot newRoot
  have outEq := (native_deterministic_execution R nativeSplice g out d probe m proof act).2
  have origin : ∀j,j∈optional d 54 (splice orderOps x rank 0 leaf) → j < top → j∈optional s 50 x := by
    intro j inTree early
    have old := origins j (outEq.symm ▸ inTree) (by omega)
    have ptr : g.mem 50=s.mem 50 :=
      (tail 50 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((uf 50 (Or.inl (by omega))).trans (af 50 (by decide)))
    have oldWords : ∀i,128 ≤ i → i<top → g.mem i=s.mem i :=
      fun i hi lo=>(heap i hi (by omega)).trans ((uf i (Or.inl lo)).trans (af i (by omega)))
    have same : optional g 50 x=optional s 50 x := by
      apply (native_transport_signature_reachable_records.2.2 B R top B (top+13) 50 50 s g x root le_rfl (by omega) ptr ?_).2
      intro p hp z hz
      have bounds : 128 ≤ p ∧ p+13 ≤ top := by
        cases x with
        | none=>exact (Finset.notMem_empty _ hp).elim
        | some x=>exact native_transport_signature_reachable_records.2.1 B R top (s.mem 50) s.mem (encode x) root p hp
      exact oldWords _ (by omega) (by omega)
    rcases Finset.mem_union.mp old with existsOld|existsLeaf
    · exact same ▸ existsOld
    · have eq : j=top := by simpa [SignatureProvenance.optional,leaf,encode,roots,g51,tip] using existsLeaf
      omega
  have total : top+13+w=top+(13+w) := by omega
  refine ⟨_,13+w,d,by omega,by omega,.seq count (.seq alloc (.seq move1 (.seq move2 (.seq move3 (.seq move4 (.seq move5 act)))))),
    di.trans ui,do'.trans uo,d6.trans total,(df 56 (by decide) (Or.inl (by omega))).trans g56,?_,dg,origin,?_⟩
  · rwa [total] at dRoot
  · intro j nr range
    simp only [freshRegs,Finset.mem_insert,not_or] at nr
    refine (df j nr.2.2.2.2.2 (by omega)).trans ((tail j nr.2.1 ?_ nr.2.2.2.2.1 nr.2.2.1 nr.2.2.2.1).trans ((uf _ (by omega)).trans (af _ nr.1)))
    intro eq;subst j;exact nr.2.2.2.2.2 (by decide)

private theorem internRoom : nativeIntern.room := by
  have look : command.room := by unfold command path terminal label field;dsimp [Cmd.room,Expr.need];decide
  have leaf : leafCmd.room := by unfold leafCmd leafFields;dsimp [emitFields,pointer,Cmd.room,Expr.need];decide
  have get : getPopulation.room := by unfold getPopulation cell;dsimp [Cmd.room,Expr.need];decide
  have keep : keepName.room := by unfold keepName;dsimp [Cmd.room,Expr.need];decide
  have query : lookupTable.room := ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨⟨by decide,by decide⟩,look⟩,⟨by decide,by decide⟩,by decide,by decide⟩
  have miss : internFresh.room := ⟨get,leaf,⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    ⟨by decide,by decide⟩,⟨by decide,by decide⟩,native_ordered_sequence_splice.1.2⟩
  exact ⟨query,⟨by decide,by decide⟩,keep,miss⟩

theorem solution : NativeInternWithProvenance.Spec := by
  refine ⟨?_,internRoom⟩
  intro R B top t k s safe bf key big cap len good free radix r7 r8 r9 old
  have positive : 1≤nameLog t := by unfold nameLog;omega
  have square : nameLog t≤(nameLog t)^2 := by nlinarith
  obtain ⟨n,u,nt,act,ui,uo,r3,r4,r3b,r4b,uf⟩ := getLookup t k s safe bf key (by omega) len good radix r7 r8 r9 old
  have ur : optionPlaced B R top u 50 t := optTransport _ s u 50 50 old le_rfl (uf 50 (by decide)) (fun j hj _ => uf j (by simp [queryRegs];omega))
  have u6 := (uf 6 (by decide)).trans free
  have test : (reg 4).small R u.mem := ⟨Or.inl (by decide),r4b⟩
  have zero : (0 : Expr).small R u.mem := by change 0<R;omega
  have preserved {j : ℕ} (nr : j∉internRegs) : j∉queryRegs ∧ j∉freshRegs ∧ j≠54 ∧ j≠56 := by
    simp only [internRegs,Finset.mem_insert,not_or] at nr
    have exc : j∉spliceRegisters := by tauto
    have h54 : j≠54 := by intro e;subst j;exact exc (by decide)
    simp [freshRegs,queryRegs]
    tauto
  cases eq : (lookup k t).found with
  | some id =>
    have name : u.mem 4=id+1 := by rw [r4,eq];rfl
    let v:=u.put 56 id
    let d:=v.put 54 (v.mem 50)
    have vf (j : ℕ) (ne : j≠56) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne ne]
    have df (j : ℕ) (ne : j≠54) : d.mem j=v.mem j := by simp [d,NatState.put,Function.update_of_ne ne]
    have copy : BEval R (.set 56 (reg 4-1)) u 1 v := by
      change BEval _ _ _ _ (u.put 56 id);rw [show id=u.mem 4-1 by omega]
      exact .set ⟨test,by change 1<R;omega⟩
    have r50 : v.mem 50=u.mem 50 := vf 50 (by decide)
    have rootv := optTransport _ u v 50 50 ur le_rfl r50 (fun j hj _ => vf j (by omega))
    have setRoot : BEval R (.set 54 (reg 50)) v 1 d := .set ⟨Or.inl (by decide),optFits _ v 50 rootv (by omega)⟩
    have d54 : d.mem 54=v.mem 50 := by simp [d,NatState.put]
    have dest := optTransport _ v d 50 54 rootv le_rfl d54 (fun j hj _ => df j (by omega))
    have run : BEval R nativeIntern s (n+(1+(1+1))) d := .seq act
      (Executes.yes (a:=(0 : Expr)) (b:=reg 4) (s:=u) ⟨zero,test⟩ (by change 0<u.mem 4;omega) (.seq copy setRoot))
    simp only [intern,eq]
    refine ⟨_,0,d,by omega,by omega,run,ui,uo,?_,?_,by simpa using dest,good,?_,?_,?_⟩
    · simpa only [Nat.add_zero] using (df 6 (by decide)).trans ((vf 6 (by decide)).trans u6)
    · exact (df 56 (by decide)).trans (by simp [v,NatState.put])
    · intro _; exact ⟨rfl,d54.trans (r50.trans (uf 50 (by decide)))⟩
    · have ptr : d.mem 54=s.mem 50 := d54.trans (r50.trans (uf 50 (by decide)))
      have eq : optional d 54 t=optional s 50 t := by
        apply (native_transport_signature_reachable_records.2.2 B R top B top 50 54 s d t old le_rfl le_rfl ptr ?_).2
        intro j hj i hi
        have big : 128 ≤ j := by
          cases t with
          | none=>exact (Finset.notMem_empty _ hj).elim
          | some x=>exact (native_transport_signature_reachable_records.2.1 B R top (s.mem 50) s.mem (encode x) old j hj).1
        exact (df _ (by omega)).trans ((vf _ (by omega)).trans (uf _ (by simp [queryRegs];omega)))
      intro j reach _
      exact eq ▸ reach
    · intro j nr _;have h:=preserved nr;exact (df j h.2.2.1).trans ((vf j h.2.2.2).trans (uf j h.1))
  | none =>
    have empty : u.mem 4=0 := by rw [r4,eq];rfl
    obtain ⟨m,w,d,mt,wt,miss,di,do',d6,d56,d54,dg,origin,df⟩ := fresh t k u (lookup k t).rank bf key big cap len good u6 r3
      (by omega) ((uf 7 (by decide)).trans r7) ((uf 8 (by decide)).trans r8) ((uf 9 (by decide)).trans r9) ur
    have run : BEval R nativeIntern s (n+(1+m)) d := .seq act
      (Executes.no (a:=(0 : Expr)) (b:=reg 4) (s:=u) ⟨zero,test⟩ (by change u.mem 4≤0;omega) miss)
    simp only [intern,eq]
    refine ⟨_,w,d,by omega,by omega,run,di.trans ui,do'.trans uo,d6,d56,d54,dg,by simp,?_,?_⟩
    · intro j reachable here
      have past := origin j reachable here
      have ptr := uf 50 (by decide)
      have eq : optional u 50 t=optional s 50 t := by
        apply (native_transport_signature_reachable_records.2.2 B R top B top 50 50 s u t old le_rfl le_rfl ptr ?_).2
        intro p hp z hz
        have big : 128 ≤ p := by
          cases t with
          | none=>exact (Finset.notMem_empty _ hp).elim
          | some x=>exact (native_transport_signature_reachable_records.2.1 B R top (s.mem 50) s.mem (encode x) old p hp).1
        exact uf _ (by simp [queryRegs];omega)
      exact eq ▸ past
    · intro j nr range;have h:=preserved nr;exact (df j h.2.1 range).trans (uf j h.1)

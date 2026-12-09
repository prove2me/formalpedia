-- Prove2me | solution 1 for DynApproxIdx.Main.native_ordered_signature_lookup
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:27:09.078246+00:00
-- url     : https://prove2.me/submissions/ec925535-207a-4ea3-a9d8-fe31a9979e92

import Definitions.hex_e6.hex_78.Def_DynApproxIdx_Main_NativeOrderedLookup
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
open DynApproxIdx.Main NativeOrderedLookup OrderedNameTable MeasuredSequence RangeTree.RAM DynBrooks
open RangeTree.RAM.Expr (reg)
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
private def Saved (s t : NatState) := s.input=t.input ∧ s.output=t.output ∧ ∀ i, i≠0 → i≠3 → i≠4 → i≠5 → t.mem i=s.mem i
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
         _ ≤ B^2 := by rw [pow_two];gcongr <;> omega
  have small := helper _ _ a b
  dsimp only [number]
  calc _ < ((parts k).1*B+(parts k).2.1)*B+B := by omega
       _ = ((parts k).1*B+(parts k).2.1+1)*B := by ring
       _ ≤ B^3 := by rw [pow_succ];gcongr <;> omega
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
  cases x <;> cases y <;> simp [digits,parts,List.cons_lt_cons_iff] <;> omega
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
      · simp [layout,triple,route,search,key,key',e,f,test,test',not_le_of_gt e,le_of_not_gt f,shift,size,size',bl,bf];omega
    · simp [layout,triple,route,search,key,e,test,le_of_not_gt e,shift,al,af];omega
theorem solution (h : ℕ) (t : Node) (g : Good orderOps h t) (B σ w : ℕ) (k : Key)
    (rk : below B k) (safe : B^3 < cap σ) (bf : B < cap σ) (s : NatState)
    (p : ℕ) (heap : stored B (cap σ) s.mem p (layout t))
    (pr : s.mem 0=p) (base : s.mem 1=B) (query : s.mem 2=number B k) (fit : t.count+1 < cap σ)
    (wide : (8*(command.degree+1))*Nat.clog 2 (σ+3) ≤ w)
    (P : Program) (ω : ℕ → BitVec w) (pc : ℕ) (c : Config w)
    (entry : c.pc=pc) (code : At P pc (command.emit.code pc)) (start : Matches s (view c)) :
    ∃ steps, steps ≤ (command.emit.size+2)*(12*(2*h+1)+3) ∧
      let out := run P ω c steps
      out.pc=pc+command.emit.size ∧ (out.mem 3).toNat=(search k t).rank ∧ (out.mem 4).toNat=nameWord (search k t).found ∧
      out.input=c.input ∧ out.output=c.output ∧
      (∀ j, Outside 64 j → j≠0 → j≠3 → j≠4 → j≠5 → out.mem j=c.mem j) ∧
      (∀ i, i<steps → ¬ IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps, (run P ω c i).coinPos=c.coinPos := by
  let a := s.put 3 0
  let b := a.put 5 1
  have capB : 1 < cap σ := by omega
  have sa := save_write s 3 0 (by simp)
  have sb := save_cat sa (save_write a 5 1 (by simp))
  have hb := preserve_store (layout t) heap (preserve_big sb)
  obtain ⟨rank,found,height⟩ := match_route k rk g (stored_fit _ heap)
  obtain ⟨n,out,trace,cost,frame,val,name⟩ := trace_path B (cap σ) k safe bf rk (layout t) b p 0 hb
    (by simp [b,a,NatState.put,pr]) (by simp [b,a,NatState.put,base]) (by simp [b,a,NatState.put,query])
    (by simp [b,a,NatState.put]) (by simp [b,a,NatState.put]) (by rw [(label_eq g).2];omega)
  have exec : BEval (cap σ) command s (1+(1+n)) out :=
    .seq (show BEval (cap σ) (.set 3 0) s 1 a from .set (by change 0<cap σ;omega))
      (.seq (show BEval (cap σ) (.set 5 1) a 1 b from .set (by change 1<cap σ;omega)) trace)
  have ram := native_command_link command (by unfold command path terminal label field; dsimp [Cmd.room,Expr.need];decide) σ w wide s out _ exec P ω pc c entry code start
  obtain ⟨j,time,pc',state,safeRun,coins⟩ := ram
  have whole := save_cat sb frame
  refine ⟨j,time.trans (Nat.mul_le_mul_left _ (by omega)),pc',?_,?_,?_,?_,?_,fun i hi => (safeRun i hi).2.2,fun i hi => (coins i hi).1⟩
  · exact (state.mem 3 (Or.inl (by decide))).trans (by rw [val,rank,Nat.zero_add])
  · exact (state.mem 4 (Or.inl (by decide))).trans (by rw [name,found])
  · exact state.input.trans (whole.1.symm.trans start.input.symm)
  · exact state.output.trans (whole.2.1.symm.trans start.output.symm)
  · intro j ext h0 h3 h4 h5;apply BitVec.eq_of_toNat_eq
    exact (state.mem _ ext).trans ((whole.2.2 _ h0 h3 h4 h5).trans (start.mem _ ext).symm)

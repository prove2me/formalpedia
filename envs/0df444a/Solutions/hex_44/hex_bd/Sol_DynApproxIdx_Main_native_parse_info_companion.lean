-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_info_companion
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:22:26.683047+00:00
-- url     : https://prove2.me/submissions/4a747035-6ed6-4fef-8c25-303f553b493d

import Definitions.hex_c3.hex_06.Def_DynApproxIdx_Main_NativeParseInfo
import Theorems.hex_ed.hex_23.Thm_DynApproxIdx_Main_measured_parse_fragment_endpoints

open DynApproxIdx.Main NativeParseInfo NativeNumericFormation RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open SignatureArena (cell pointer SafeRead emitFields extend)

private theorem leafMeaning (op : FragmentPass) (name : ParseSymbol→ℕ) (a : ParseSymbol) :
    leaf (name a) a.spell.length (flag op a)=encode op name (MeasuredParseEndpoints.info op [a]) := by
  cases op <;> simp [encode,leaf,MeasuredParseEndpoints.info,fragmentSpelling,FragmentPass.apply,runLevel,parseRuns,halfLevel,MeasuredParseEndpoints.runPrefix,flag]

private theorem combined (op : FragmentPass) (name : ParseSymbol→ℕ) (a b : MeasuredParseEndpoints.Info)
    (ac : a.count≠0) (bc : b.count≠0) (af al bf bl : ParseSymbol) (firstA : a.first=some af) (lastA : a.last=some al)
    (firstB : b.first=some bf) (lastB : b.last=some bl) (ff : name af=name bf ↔ af=bf)
    (ll : name bl=name al ↔ bl=al) (lf : name al=name bf ↔ al=bf) :
    combine (kind op) (encode op name a) (encode op name b)=encode op name (MeasuredParseEndpoints.combine op a b) := by
  cases op with
  | runs =>
    by_cases edge : al=bf
    · subst bf
      simp [MeasuredParseEndpoints.combine,ac,bc,encode,combine,kind,rebate,MeasuredParseEndpoints.rebate,fragmentChildStep,
        flag,firstA,firstB,lastA,lastB,ff,ll]
    · simp [MeasuredParseEndpoints.combine,ac,bc,encode,combine,kind,rebate,MeasuredParseEndpoints.rebate,fragmentChildStep,
        flag,firstA,firstB,lastA,lastB,ff,ll,lf,edge]
  | half S =>
    by_cases u : al∈S <;> by_cases v : bf∈S <;>
      simp [MeasuredParseEndpoints.combine,ac,bc,encode,combine,kind,rebate,MeasuredParseEndpoints.rebate,fragmentChildStep,
        flag,firstA,firstB,lastA,lastB,ff,ll,u,v]

private theorem parentMeaning (op : FragmentPass) (name : ParseSymbol→ℕ) (a b : List ParseSymbol)
    (na : a≠[]) (nb : b≠[]) (faithful : ∀u∈a++b,∀v∈a++b,name u=name v → u=v) :
    combine (kind op) (encode op name (MeasuredParseEndpoints.info op a)) (encode op name (MeasuredParseEndpoints.info op b))=
      encode op name (MeasuredParseEndpoints.info op (a++b)) := by
  have empty : MeasuredSequence.Sound (MeasuredParseEndpoints.ops op) none := by intro tr mem;cases mem
  rw [(measured_parse_fragment_endpoints op none empty 0).2.2.1 a b]
  obtain ⟨x,xt,rfl⟩:=List.exists_cons_of_ne_nil na
  obtain ⟨y,yt,rfl⟩:=List.exists_cons_of_ne_nil nb
  let al:=(x::xt).getLast na
  let bl:=(y::yt).getLast nb
  have fa : x∈(x::xt)++(y::yt) := List.mem_append_left _ (by simp)
  have fb : y∈(x::xt)++(y::yt) := List.mem_append_right _ (by simp)
  have la : al∈(x::xt)++(y::yt) := List.mem_append_left _ (List.getLast_mem na)
  have lb : bl∈(x::xt)++(y::yt) := List.mem_append_right _ (List.getLast_mem nb)
  exact combined op name _ _ (by change (x::xt).length≠0;simp) (by change (y::yt).length≠0;simp) x al y bl rfl
    (List.getLast?_eq_some_getLast na) rfl (List.getLast?_eq_some_getLast nb) ⟨faithful _ fa _ fb,congrArg name⟩
      ⟨faithful _ lb _ la,congrArg name⟩ ⟨faithful _ la _ fb,congrArg name⟩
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

private def Quiet (m n : ℕ→ℕ) := ∀j,(j<7 ∨ 15<j) → n j=m j
private def Value (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := ∀ n : ℕ→ℕ,Quiet s.mem n → e.eval n=x ∧ e.small R n
private theorem vLit {R} (s : NatState) (x : ℕ) (fit : x<R) : Value R s (.lit x) x := fun _ _=>⟨rfl,fit⟩
private theorem vCell {R} (s : NatState) (r i p x : ℕ) (rh : 15<r) (rf : r<64) (lo : 128 ≤ p) (ad : p+i<R)
    (ptr : s.mem r=p) (val : s.mem (p+i)=x) (fit : x<R) : Value R s (cell r i) x := by
  intro m fr
  have br:=(fr r (Or.inr rh)).trans ptr
  have v:=(fr (p+i) (Or.inr (by omega))).trans val
  refine ⟨?_,⟨⟨Or.inl rf,by omega⟩,by change i<R;omega⟩,Or.inr ?_,?_⟩
  · change m (m r+i)=x;rwa [br]
  · change 128 ≤ m r+i;omega
  · change m (m r+i)<R;rw [br,v];exact fit
private theorem vBinary {R} {s : NatState} {a b : Expr} {x y : ℕ} (f : Op) (ha : Value R s a x) (hb : Value R s b y) :
    Value R s (.bin f a b) (f.nat x y) := by
  intro m fr;obtain ⟨u,v⟩:=ha m fr;obtain ⟨w,z⟩:=hb m fr;exact ⟨by simp [Expr.eval,u,w],v,z⟩

private theorem loadRun {R : ℕ} (s u : NatState) (r : ℕ) (es : List Expr) (xs : List ℕ)
    (spec : List.Forall₂ (Value R s) es xs) (lo : 7≤r) (hi : r+xs.length≤16) (start : Quiet s.mem u.mem) :
    ∃ d : NatState,BEval R (loadRegisters r es) u xs.length d ∧ d.input=u.input ∧ d.output=u.output ∧
      wordsAt d.mem r xs ∧ ∀j,(j<r ∨ r+xs.length≤j) → d.mem j=u.mem j := by
  induction spec generalizing u r with
  | nil => exact ⟨u,.skip _,rfl,rfl,by intro i h;change i<0 at h;omega,fun _ _=>rfl⟩
  | @cons e x es xs he tail ih =>
    let v:=u.put r x
    have vf {j : ℕ} (h : j≠r) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne h]
    have value:=he u.mem start
    have set : BEval R (.set r e) u 1 v := by change BEval _ _ _ _ (u.put r x);rw [←value.1];exact .set value.2
    have next : Quiet s.mem v.mem := by intro j h;exact (vf (by simp only [List.length_cons] at hi;omega)).trans (start j h)
    obtain ⟨d,tr,di,do',at',frame⟩:=ih v (r+1) (by omega) (by simp only [List.length_cons] at hi;omega) next
    refine ⟨d,by simpa only [loadRegisters,List.length_cons,Nat.add_comm 1] using (Executes.seq set tr),di,do',?_,?_⟩
    · change wordsAt d.mem r ([x]++xs);apply arrCat.mpr
      refine ⟨?_,at'⟩
      intro i ib;change i<1 at ib;have z : i=0 := by omega
      subst i;simp only [Nat.add_zero];exact (frame r (Or.inl (by omega))).trans (by simp [v,NatState.put])
    · intro j h;simp only [List.length_cons] at h;exact (frame j (by omega)).trans (vf (by omega))

private theorem writeOut {R dst} (a : Summary) (s : NatState) (lo : 128 ≤ dst) (cap : dst+19<R) (ptr : s.mem 24=dst)
    (values : wordsAt s.mem 7 a.words) (fits : Bounds R a) :
    ∃ d : NatState,BEval R install s 9 d ∧ d.input=s.input ∧ d.output=s.output ∧ stored d.mem dst a ∧
      ∀j,(j<dst+10 ∨ dst+19≤j) → d.mem j=s.mem j := by
  have valid (i : ℕ) (ih : i<9) : s.mem (7+i)<R := by
    have li : i<a.words.length := by simpa [Summary.words] using ih
    rw [values i li,getElem!_pos a.words i li];exact fits _ (List.getElem_mem li)
  have read (r : ℕ) (rlo : 7≤r) (rhi : r≤15) : SafeRead dst s.mem (reg r) ∧ (reg r).small R s.mem := by
    have y:=valid (r-7) (by omega)
    rw [show 7+(r-7)=r by omega] at y
    exact ⟨by change r<dst;omega,Or.inl (by omega),y⟩
  have all (e : Expr) (mem : e∈outputFields) : SafeRead dst s.mem e ∧ e.small R s.mem := by
    simp only [outputFields,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact read _ (by decide) (by decide)
  obtain ⟨d,tr,di,do',fr⟩:=emit_run R dst 24 10 outputFields s (by decide) ptr lo (by change dst+10+9<R;omega) all
  have row : outputFields.map (Expr.eval s.mem)=a.words := by
    have at' (i : ℕ) (hi : i<9) : s.mem (7+i)=a.words[i]! := values i (by simpa [Summary.words] using hi)
    cases a with | mk c v p f l g t fs ls =>
      simp only [outputFields,List.map_cons,List.map_nil,Expr.eval,Summary.words]
      exact congrArg₂ List.cons (at' 0 (by decide)) (congrArg₂ List.cons (at' 1 (by decide)) (congrArg₂ List.cons (at' 2 (by decide))
        (congrArg₂ List.cons (at' 3 (by decide)) (congrArg₂ List.cons (at' 4 (by decide)) (congrArg₂ List.cons (at' 5 (by decide))
        (congrArg₂ List.cons (at' 6 (by decide)) (congrArg₂ List.cons (at' 7 (by decide)) (congrArg (·::[]) (at' 8 (by decide))))))))))
  refine ⟨d,tr,di,do',?_,?_⟩
  · intro i hi;rw [fr,row,extend,if_pos (by omega),show dst+10+i-(dst+10)=i by omega,List.getElem?_eq_getElem hi,getElem!_pos a.words i hi];rfl
  · intro j h;rw [fr,row];rcases h with low|high
    · simp [extend,show ¬dst+10≤j by omega]
    · simp [extend,show dst+10≤j by omega,List.getElem?_eq_none (by simp [Summary.words];omega : a.words.length≤j-(dst+10))]
private def Assigned (R max : ℕ) (cmd : Cmd) (s : NatState) (r val : ℕ) :=
  ∃ (cost : ℕ) (d : NatState),cost ≤ max ∧ BEval R cmd s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
    d.mem r=val ∧ ∀j,j≠r → d.mem j=s.mem j
private theorem idle (R : ℕ) (s : NatState) (r : ℕ) : Assigned R 0 .skip s r (s.mem r) :=
  ⟨0,s,le_rfl,.skip _,rfl,rfl,rfl,fun _ _=>rfl⟩
private theorem assign {R r} (s : NatState) (e : Expr) (x : ℕ) (eq : e.eval s.mem=x) (small : e.small R s.mem) :
    Assigned R 1 (.set r e) s r x := by
  subst x;exact ⟨1,_,le_rfl,.set small,rfl,rfl,by simp [NatState.put],fun j ne=>by simp [NatState.put,Function.update_of_ne ne]⟩
private theorem condLT {R r k} (s : NatState) {e f : Expr} {x y v : ℕ} (X : e.eval s.mem=x ∧ e.small R s.mem)
    (Y : f.eval s.mem=y ∧ f.small R s.mem) {a b : Cmd} (less : x<y → Assigned R k a s r v) (more : y≤x → Assigned R k b s r v) :
    Assigned R (k+1) (.ifLt e f a b) s r v := by
  by_cases lt : x<y
  · obtain ⟨n,d,nt,act,rest⟩:=less lt
    exact ⟨_,d,by omega,Executes.yes ⟨X.2,Y.2⟩ (by rw [X.1,Y.1];exact lt) act,rest⟩
  · obtain ⟨n,d,nt,act,rest⟩:=more (by omega)
    exact ⟨_,d,by omega,Executes.no ⟨X.2,Y.2⟩ (by rw [X.1,Y.1];omega) act,rest⟩
private theorem assignedWiden {R r k k' cmd s v} (h : Assigned R k cmd s r v) (le : k≤k') : Assigned R k' cmd s r v := by
  obtain ⟨n,d,nt,rest⟩:=h;exact ⟨n,d,nt.trans le,rest⟩
private theorem eqGuard {R r k} (s : NatState) (e f : Expr) {x y v : ℕ} (X : e.eval s.mem=x ∧ e.small R s.mem)
    (Y : f.eval s.mem=y ∧ f.small R s.mem) {cmd : Cmd} (body : Assigned R k cmd s r v) :
    Assigned R (k+2) (whenEq e f cmd) s r (if x=y then v else s.mem r) := by
  refine condLT s X Y (fun lt => ?_) (fun le => ?_)
  · rw [if_neg (by omega)];exact assignedWiden (idle R s r) (by omega)
  · refine condLT s Y X (fun lt => ?_) (fun le' => ?_)
    · rw [if_neg (by omega)];exact assignedWiden (idle R s r) (by omega)
    · rw [if_pos (by omega)];exact body

private theorem readSummary {R} (s : NatState) (a : Summary) (r p : ℕ) (rh : 15<r) (rf : r<64) (big : 128 ≤ p)
    (cap : p+19<R) (ptr : s.mem r=p) (old : stored s.mem p a) (bounds : Bounds R a) (i : ℕ) (hi : i<9) :
    Value R s (cell r (10+i)) (a.words[i]!) := by
  have iv : i<a.words.length := by simpa [Summary.words] using hi
  refine vCell s _ _ p _ rh rf big (by omega) ptr ?_ ?_
  · rw [←Nat.add_assoc];exact old i iv
  · rw [getElem!_pos a.words i iv];exact bounds _ (List.getElem_mem iv)

private def initial (a b : Summary) : Summary :=
  ⟨a.count+b.count,a.raw+b.raw,a.parents+b.parents,a.first,b.last,a.leading,b.trailing,a.firstSide,b.lastSide⟩

private theorem lowerLeaf {R p dst id arity width side} (s : NatState) (pLo : 128 ≤ p) (pcap : p+13<R)
    (lo : 128 ≤ dst) (cap : dst+19<R) (idx : id+1<R) (ar : arity<R) (wi : width<R) (mult : arity*width<R) (flagMax : side≤1)
    (src : s.mem 23=p) (toD : s.mem 24=dst) (s1 : s.mem (p+1)=id) (s2 : s.mem (p+2)=side+1)
    (s3 : s.mem (p+3)=arity) (s4 : s.mem (p+4)=width) : Builds R dst NativeParseInfo.leafCmd s (leaf id (arity*width) side) := by
  have one:=vLit (R:=R) s 1 (by omega)
  have f1:=vCell (R:=R) s 23 1 p id (by decide) (by decide) pLo (by omega) src s1 (by omega)
  have f2:=vCell (R:=R) s 23 2 p (side+1) (by decide) (by decide) pLo (by omega) src s2 (by omega)
  have f3:=vCell (R:=R) s 23 3 p arity (by decide) (by decide) pLo (by omega) src s3 ar
  have f4:=vCell (R:=R) s 23 4 p width (by decide) (by decide) pLo (by omega) src s4 wi
  have idVal:=vBinary .add f1 one;have prod:=vBinary .mul f3 f4
  have sideVal : Value R s (cell 23 2-1) side := by change Value R s (.bin .sub (cell 23 2) (.lit 1)) side;simpa [Op.nat] using vBinary .sub f2 one
  let a:=leaf id (arity*width) side
  have vals : List.Forall₂ (Value R s) NativeParseInfo.leafFields a.words :=
    .cons one (.cons prod (.cons one (.cons idVal (.cons idVal (.cons one (.cons one (.cons sideVal (.cons sideVal .nil))))))))
  obtain ⟨v,run,vi,vo,row,vf⟩:=loadRun s s 7 _ _ vals (by decide) (by change 7+9≤16;decide) (fun _ _=>rfl)
  have frame {j : ℕ} (h : j<7 ∨ 15<j) : v.mem j=s.mem j := vf j (by change j<7 ∨ 7+9≤j;omega)
  have bounds : Bounds R a := by
    intro n h;simp [a,leaf,Summary.words] at h;omega
  obtain ⟨d,emit,di,do',rec,df⟩:=writeOut a v lo cap ((frame (Or.inr (by decide : 15<24))).trans toD) row bounds
  exact ⟨_,d,by change 9+9≤32;decide,.seq run emit,di.trans vi,do'.trans vo,rec,fun j ex range=>(df j range).trans (frame ex)⟩
private theorem buildParent {R l r dst} (mode : Pass) (a b : Summary) (s : NatState) (lLo : 128 ≤ l) (lcap : l+19<R)
    (rLo : 128 ≤ r) (rcap : r+19<R) (lo : 128 ≤ dst) (cap : dst+19<R) (ok : fits R a b) (lptr : s.mem 25=l) (rptr : s.mem 26=r)
    (toD : s.mem 24=dst) (left : stored s.mem l a) (right : stored s.mem r b) : Builds R dst (NativeParseInfo.parentCmd mode) s (combine mode a b) := by
  obtain ⟨av,bv,count,raw,pay,lead,trail⟩:=ok
  have L (i : ℕ) (h : i<9) := readSummary s a 25 l (by decide) (by decide) lLo lcap lptr left av i h
  have Q (i : ℕ) (h : i<9) := readSummary s b 26 r (by decide) (by decide) rLo rcap rptr right bv i h
  have vals : List.Forall₂ (Value R s) NativeParseInfo.parentFields (initial a b).words :=
    .cons (vBinary .add (L 0 (by decide)) (Q 0 (by decide))) (.cons (vBinary .add (L 1 (by decide)) (Q 1 (by decide)))
    (.cons (vBinary .add (L 2 (by decide)) (Q 2 (by decide))) (.cons (L 3 (by decide)) (.cons (Q 4 (by decide)) (.cons (L 5 (by decide))
    (.cons (Q 6 (by decide)) (.cons (L 7 (by decide)) (.cons (Q 8 (by decide)) .nil))))))))
  obtain ⟨u,load,ui,uo,row,uf⟩:=loadRun s s 7 _ _ vals (by decide) (by change 7+9≤16;decide) (fun _ _=>rfl)
  have quietU : Quiet s.mem u.mem := fun j h=>uf j (by change j<7 ∨ 7+9≤j;omega)
  have u9 : u.mem 9=a.parents+b.parents := row 2 (by simp [Summary.words])
  have u12 : u.mem 12=a.leading := row 5 (by simp [Summary.words])
  have u13 : u.mem 13=b.trailing := row 6 (by simp [Summary.words])
  have deduct : Assigned R 1 discount u 9 (a.parents+b.parents-1) := assign u _ _
    (by change u.mem 9-1=_;rw [u9]) ⟨⟨Or.inl (by decide),by omega⟩,by change 1<R;omega⟩
  have al : (cell 25 14).eval u.mem=a.last ∧ (cell 25 14).small R u.mem := L 4 (by decide) u.mem quietU
  have bf : (cell 26 13).eval u.mem=b.first ∧ (cell 26 13).small R u.mem := Q 3 (by decide) u.mem quietU
  have as' : (cell 25 18).eval u.mem=a.lastSide ∧ (cell 25 18).small R u.mem := L 8 (by decide) u.mem quietU
  have bs : (cell 26 17).eval u.mem=b.firstSide ∧ (cell 26 17).small R u.mem := Q 7 (by decide) u.mem quietU
  have zero : (0 : Expr).eval u.mem=0 ∧ (0 : Expr).small R u.mem := ⟨rfl,by change 0<R;omega⟩
  have rebateRun : Assigned R 3 (credit mode) u 9 (combine mode a b).parents := by
    cases mode with
    | runs =>
      have t:=eqGuard u _ _ al bf deduct
      by_cases eq : a.last=b.first <;> simpa [credit,combine,rebate,eq,u9] using t
    | pairs =>
      apply condLT u zero as'
      · intro positive;apply condLT u zero bs
        · intro pos;have h : b.firstSide≠0 := by omega
          simpa [combine,rebate,h,u9] using assignedWiden (idle R u 9) (by decide : 0≤1)
        · intro nonpos;have eq : b.firstSide=0 := by omega
          simpa [combine,rebate,positive,eq] using deduct
      · intro nonpos;have h : ¬0<a.lastSide := by omega
        simpa [combine,rebate,h,u9] using assignedWiden (idle R u 9) (by decide : 0≤2)
  obtain ⟨n,v,nt,one,vi,vo,v9,vf⟩:=rebateRun
  have quietV : Quiet s.mem v.mem := fun j h => (vf j (by omega)).trans (quietU j h)
  have v12 := (vf 12 (by decide)).trans u12
  have AL : (cell 25 15).eval v.mem=a.leading ∧ (cell 25 15).small R v.mem := L 5 (by decide) v.mem quietV
  have AC : (cell 25 10).eval v.mem=a.count ∧ (cell 25 10).small R v.mem := L 0 (by decide) v.mem quietV
  have AF : (cell 25 13).eval v.mem=a.first ∧ (cell 25 13).small R v.mem := L 3 (by decide) v.mem quietV
  have BF : (cell 26 13).eval v.mem=b.first ∧ (cell 26 13).small R v.mem := Q 3 (by decide) v.mem quietV
  have plusL := vBinary .add (L 0 (by decide)) (Q 5 (by decide)) v.mem quietV
  have newL : Assigned R 1 (.set 12 (cell 25 10+cell 26 15)) v 12 (a.count+b.leading) := assign _ _ _ plusL.1 plusL.2
  have leadRun : Assigned R 5 extendLeading v 12 (combine mode a b).leading := by
    have t:=eqGuard v _ _ AL AC (eqGuard v _ _ AF BF newL)
    by_cases h : a.leading=a.count <;> by_cases e : a.first=b.first <;> simpa [combine,extendLeading,h,e,v12] using t
  obtain ⟨k,z,kt,two,zi,zo,z12,zf⟩:=leadRun
  have quietZ : Quiet s.mem z.mem := fun j h => (zf j (by omega)).trans (quietV j h)
  have z13 := (zf 13 (by decide)).trans ((vf 13 (by decide)).trans u13)
  have BT : (cell 26 16).eval z.mem=b.trailing ∧ (cell 26 16).small R z.mem := Q 6 (by decide) z.mem quietZ
  have BC : (cell 26 10).eval z.mem=b.count ∧ (cell 26 10).small R z.mem := Q 0 (by decide) z.mem quietZ
  have BL : (cell 26 14).eval z.mem=b.last ∧ (cell 26 14).small R z.mem := Q 4 (by decide) z.mem quietZ
  have AL' : (cell 25 14).eval z.mem=a.last ∧ (cell 25 14).small R z.mem := L 4 (by decide) z.mem quietZ
  have plusT := vBinary .add (Q 0 (by decide)) (L 6 (by decide)) z.mem quietZ
  have newT : Assigned R 1 (.set 13 (cell 26 10+cell 25 16)) z 13 (b.count+a.trailing) := assign _ _ _ plusT.1 plusT.2
  have trailRun : Assigned R 5 extendTrailing z 13 (combine mode a b).trailing := by
    have t:=eqGuard z _ _ BT BC (eqGuard z _ _ BL AL' newT)
    by_cases h : b.trailing=b.count <;> by_cases e : b.last=a.last <;> simpa [combine,extendTrailing,h,e,z13] using t
  obtain ⟨m,y,mt,three,yi,yo,y13,yf⟩:=trailRun
  have quietY : Quiet s.mem y.mem := fun j h => (yf j (by omega)).trans (quietZ j h)
  have same (j : ℕ) (h1 : j≠9) (h2 : j≠12) (h3 : j≠13) : y.mem j=u.mem j := (yf j h3).trans ((zf j h2).trans (vf j h1))
  have final : wordsAt y.mem 7 (combine mode a b).words := by
    intro i hi;change i<9 at hi;interval_cases i
    · exact (same _ (by decide) (by decide) (by decide)).trans (row 0 (by simp [Summary.words]))
    · exact (same _ (by decide) (by decide) (by decide)).trans (row 1 (by simp [Summary.words]))
    · exact (yf _ (by decide)).trans ((zf _ (by decide)).trans v9)
    · exact (same _ (by decide) (by decide) (by decide)).trans (row 3 (by simp [Summary.words]))
    · exact (same _ (by decide) (by decide) (by decide)).trans (row 4 (by simp [Summary.words]))
    · exact (yf _ (by decide)).trans z12
    · exact y13
    · exact (same _ (by decide) (by decide) (by decide)).trans (row 7 (by simp [Summary.words]))
    · exact (same _ (by decide) (by decide) (by decide)).trans (row 8 (by simp [Summary.words]))
  have valid : Bounds R (combine mode a b) := by
    have fa:=av a.first (by simp [Summary.words]);have lb:=bv b.last (by simp [Summary.words])
    have lg:=av a.leading (by simp [Summary.words]);have tg:=bv b.trailing (by simp [Summary.words])
    have fs:=av a.firstSide (by simp [Summary.words]);have ls:=bv b.lastSide (by simp [Summary.words])
    intro j present
    simp only [combine,Summary.words,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | omega | split <;> omega
  obtain ⟨d,emit,di,do',rec,df⟩:=writeOut _ y lo cap ((quietY 24 (Or.inr (by decide))).trans toD) final valid
  refine ⟨_,d,by change 9+(n+(k+(m+9)))≤32;omega,.seq load (.seq one (.seq two (.seq three emit))),
    di.trans (yi.trans (zi.trans (vi.trans ui))),do'.trans (yo.trans (zo.trans (vo.trans uo))),rec,fun j ex range=>(df j range).trans (quietY j ex)⟩
private theorem buildRoom : NativeParseInfo.leafCmd.room ∧ ∀ mode,(NativeParseInfo.parentCmd mode).room := by
  constructor
  · unfold NativeParseInfo.leafCmd NativeParseInfo.leafFields install outputFields
    dsimp [loadRegisters,emitFields,cell,pointer,Cmd.room,Expr.need]
    repeat' apply And.intro <;> decide
  · intro mode;cases mode <;> unfold NativeParseInfo.parentCmd NativeParseInfo.parentFields install outputFields <;>
      dsimp [extendLeading,extendTrailing,credit,discount,whenEq,loadRegisters,emitFields,cell,pointer,Cmd.room,Expr.need] <;> (repeat' apply And.intro) <;> decide

theorem solution : NativeParseInfoSpec ∧
    (∀ (op : FragmentPass) (name : ParseSymbol→ℕ) (x : ParseSymbol),
      leaf (name x) x.spell.length (flag op x)=encode op name (MeasuredParseEndpoints.info op [x])) ∧
    ∀ (op : FragmentPass) (name : ParseSymbol→ℕ) (a b : List ParseSymbol),
      a≠[] → b≠[] → (∀u∈a++b,∀v∈a++b,name u=name v → u=v) →
      combine (kind op) (encode op name (MeasuredParseEndpoints.info op a)) (encode op name (MeasuredParseEndpoints.info op b))=
        encode op name (MeasuredParseEndpoints.info op (a++b)) := by
  exact ⟨⟨fun _ _ _ _ _ _ _ s => lowerLeaf s,fun mode _ _ _ _ a b s => buildParent mode a b s,buildRoom⟩,leafMeaning,parentMeaning⟩

-- Prove2me | solution 1 for DynApproxIdx.Main.native_splice_source_provenance
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:14:21.871194+00:00
-- url     : https://prove2.me/submissions/9a6308b6-72d0-484b-bf25-6c1ab253787d

import Definitions.hex_89.hex_dd.Def_DynApproxIdx_Main_NativeSpliceProvenance

namespace DynApproxIdx.Main.SignatureOriginProof
open NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM

open _root_.DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private class Origin where
  cut : ℕ
  allowed : Finset ℕ
variable [O : Origin]
set_option linter.unusedSectionVars false

private structure Certified (top p : ℕ) (fields : Fin 13→Prop) : Prop where
  old : p<O.cut → p∈O.allowed
  lower : O.cut≤top
  atWord : ∀ i,fields i

private instance {top p F} : CoeFun (Certified top p F) (fun _=>∀i,F i) := ⟨Certified.atWord⟩

private def placed (B R top : ℕ) (m : ℕ → ℕ) (p : ℕ) (t : Bin) : Prop :=
  128 ≤ p ∧ p+13 ≤ top ∧ Certified top p (fun i : Fin 13 => m (p+i)=(t.fields (m (p+5)) (m (p+6)))[i.val]!) ∧
  match t with
  | .tip k n => below B k ∧ n+1 < R
  | .fork _ a b => placed B R top m (m (p+5)) a ∧ placed B R top m (m (p+6)) b
private theorem cursorBound {B R top m p} (a : Bin) (h : placed B R top m p a) : O.cut≤top := by cases a <;> exact h.2.2.1.lower
private structure Constructed (B R top records ticks : ℕ) (cmd : Cmd) (s d : NatState) (a : Bin) : Prop where
  trace : BEval R cmd s ticks d
  input : d.input=s.input
  output : d.output=s.output
  cursor : d.mem 6=top+13*records
  root : d.mem 14=top+13*(records-1)
  layout : placed B R (top+13*records) d.mem (d.mem 14) a
  frame : ∀j,j∉joinRegisters → (j<top ∨ top+13*records≤j) → d.mem j=s.mem j

private def NativeBalancedNodesSpec : Prop :=
  (∀ t : Node,(encode t).raw=layout t) ∧
  (∀ (h : ℕ) (t : Node), Good orderOps h t → (encode t).height=h ∧ (encode t).raw.entries=t.contents ∧
    (encode t).raw.entries.length=t.count) ∧
  (∀ (B R top left right arity : ℕ) (s : NatState) (a b : Bin),
    11≤left → left<64 → 11≤right → right<64 → B<R → arity<R → top+13<R → a.height<R →
    a.raw.entries.length+b.raw.entries.length<R → s.mem 6=top →
    placed B R top s.mem (s.mem left) a → placed B R top s.mem (s.mem right) b →
    ∃d, Constructed B R top 1 18 (combineCall left right arity) s d (.fork arity a b)) ∧
  (∀ (B R top : ℕ) (s : NatState) (a b c : Bin), B<R → 3<R → top+26<R → a.height<R → b.height<R →
    a.raw.entries.length+b.raw.entries.length+c.raw.entries.length<R → s.mem 6=top →
    placed B R top s.mem (s.mem 11) a → placed B R top s.mem (s.mem 12) b →
    placed B R top s.mem (s.mem 13) c →
    ∃d, Constructed B R top 2 36 tripleCall s d (.fork 3 a (.fork 2 b c))) ∧
  pairCall.room ∧ tripleCall.room

private def stacked (B R top : ℕ) (m : ℕ → ℕ) (p : ℕ) : List Node → Prop
  | [] => p=0
  | t::ts => 128≤p ∧ p+2≤top ∧ placed B R top m (m (p+1)) (encode t) ∧ stacked B R top m (m p) ts

private def NativeSpineDescentSpec : Prop :=
  (∀ (rev : Bool) (R B top f h : ℕ) (tree : Node) (parents : List Node) (s : NatState),
    Good orderOps h tree → f≤h → top+2*f<R → s.mem 6=top → s.mem 17=f →
    placed B R top s.mem (s.mem 15) (encode tree) → stacked B R top s.mem (s.mem 19) parents →
    let route := spineRoute rev f tree
    ∃ (steps : ℕ) (d : NatState), steps≤8*f+1 ∧ BEval R (descend rev) s steps d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+2*f ∧ d.mem 17=0 ∧
      placed B R (top+2*f) d.mem (d.mem 15) (encode route.1) ∧
      stacked B R (top+2*f) d.mem (d.mem 19) (route.2++parents) ∧
      ∀j,j∉descentRegisters → (j<top ∨ top+2*f≤j) → d.mem j=s.mem j) ∧
  (∀rev,(descend rev).room)

private def slotHolds (B R top : ℕ) (m : ℕ → ℕ) (r : ℕ) : PointerSlot → Prop
  | .unused => True
  | .nil => m r=0
  | .tree a => placed B R top m (m r) a

private def TableHolds (B R top : ℕ) (s : NatState) (T : PointerTable) :=
  ∀r,20≤r → r<64 → slotHolds B R top s.mem r (T r)

private def NativeSignatureAssemblySpec : Prop :=
  (∀ (R B top : ℕ) (T : PointerTable) (prog : List NodeAction) (s : NatState),
    B<R → 128 ≤ top → top+(prog.map NodeAction.words).sum<R → s.mem 6=top → TableHolds B R top s T →
    Assembly.valid R T prog → ∃ d : NatState,
      BEval R (Assembly.emit prog) s (prog.map NodeAction.ticks).sum d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+(prog.map NodeAction.words).sum ∧ TableHolds B R (top+(prog.map NodeAction.words).sum) d (Assembly.run T prog) ∧
      ∀j,j∉joinRegisters → j∉prog.map NodeAction.dest → (j<top ∨ top+(prog.map NodeAction.words).sum≤j) → d.mem j=s.mem j) ∧
  (∀prog,Assembly.room prog → (Assembly.emit prog).room)

private def packPlaced (B R top : ℕ) (s : NatState) : Fragment → Prop
  | .one z => placed B R top s.mem (s.mem 20) (encode z) ∧ s.mem 21=0
  | .two z y => placed B R top s.mem (s.mem 20) (encode z) ∧ placed B R top s.mem (s.mem 21) (encode y)

private def sidesPlaced (B R top : ℕ) (s : NatState) : Sides → Prop
  | .one a => placed B R top s.mem (s.mem 26) (encode a)
  | .two a b => placed B R top s.mem (s.mem 26) (encode a) ∧ placed B R top s.mem (s.mem 27) (encode b)

private def NativeSpineRebalanceSpec : Prop :=
  (∀ (rev : Bool) (R B top h : ℕ) (a : Sides) (z : Fragment) (s : NatState),
    B<R → top+26<R → h<R → a.weight+fragWeight z<R → a.good h → z.good orderOps h → s.mem 6=top →
    sidesPlaced B R top s a → packPlaced B R top s z →
    let cmd := Assembly.emit (mergePlan rev a.isTwo (fragTwo z))
    ∃ (cost words : ℕ) (d : NatState), cost≤39 ∧ words≤26 ∧ BEval R cmd s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+words ∧ packPlaced B R (top+words) d (merged rev a z) ∧
      (merged rev a z).good orderOps (h+1) ∧ fragWeight (merged rev a z)=a.weight+fragWeight z ∧
      ∀j,j∉mergeRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧
  (∀ rev triple two,(Assembly.emit (mergePlan rev triple two)).room)

private def NativeSpinePopSpec : Prop :=
  (∀ (rev : Bool) (R B top h : ℕ) (tree : Node) (parents : List Node) (z : Fragment) (s : NatState),
    B<R → top+26<R → h<R → (siblings rev tree).weight+fragWeight z<R → Good orderOps (h+1) tree →
    z.good orderOps h → s.mem 6=top → stacked B R top s.mem (s.mem 19) (tree::parents) → packPlaced B R top s z →
    ∃ (cost words : ℕ) (d : NatState), cost≤45 ∧ words≤26 ∧ BEval R (popFrame rev) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+words ∧ packPlaced B R (top+words) d (merged rev (siblings rev tree) z) ∧
      stacked B R (top+words) d.mem (d.mem 19) parents ∧
      (merged rev (siblings rev tree) z).good orderOps (h+1) ∧
      fragWeight (merged rev (siblings rev tree) z)=(siblings rev tree).weight+fragWeight z ∧
      ∀j,j∉popRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧
  (∀rev,(popFrame rev).room)

private def NativeBalancedSpineJoinSpec : Prop :=
  (∀ (rev : Bool) (R B top h f : ℕ) (large small : Node) (s : NatState),
    B<R → top+28*f<R → h+f<R → large.count+small.count<R → Good orderOps (h+f) large → Good orderOps h small →
    s.mem 6=top → s.mem 17=f → s.mem 19=0 → placed B R top s.mem (s.mem 15) (encode large) →
    placed B R top s.mem (s.mem 16) (encode small) →
    ∃ (cost words : ℕ) (d : NatState),cost≤54*f+4 ∧ words≤28*f ∧ BEval R (joinedSpine rev) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+words ∧ packPlaced B R (top+words) d (spine orderOps rev f large small) ∧
      (spine orderOps rev f large small).good orderOps (h+f) ∧ fragWeight (spine orderOps rev f large small)=large.count+small.count ∧
      ∀j,j∉spineWorkRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧
  (∀rev,(joinedSpine rev).room)

private def NativePersistentJoinSpec : Prop :=
  (∀ (R B top : ℕ) (a b : Node) (s : NatState),
    B<R → top+28*heightDistance a b+13<R → max a.height b.height<R → a.count+b.count<R →
    Good orderOps a.height a → Good orderOps b.height b → s.mem 6=top →
    placed B R top s.mem (s.mem 30) (encode a) → placed B R top s.mem (s.mem 31) (encode b) →
    ∃ (cost words : ℕ) (d : NatState),cost≤54*heightDistance a b+29 ∧ words≤28*heightDistance a b+13 ∧
      BEval R nativeJoin s cost d ∧ d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧
      placed B R (top+words) d.mem (d.mem 20) (encode (join orderOps a b)) ∧
      Good orderOps (join orderOps a b).height (join orderOps a b) ∧
      ∀j,j∉joinWorkRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧ nativeJoin.room

private def rankStack (B R top : ℕ) (m : ℕ → ℕ) (p : ℕ) : List (Node×ℕ) → Prop
  | [] => p=0
  | (t,slot)::ts => 128 ≤ p ∧ p+3≤top ∧ m (p+2)=slot ∧ placed B R top m (m (p+1)) (encode t) ∧
      rankStack B R top m (m p) ts

private def NativeRankRoutingSpec : Prop :=
  (∀ (R B top n h : ℕ) (t : Node) (ps : List (Node×ℕ)) (s : NatState),
    top+3*h<R → t.count<R → n<R → Good orderOps h t → s.mem 6=top → s.mem 35=n →
    placed B R top s.mem (s.mem 38) (encode t) → rankStack B R top s.mem (s.mem 34) ps →
    let route := rankRoute h t n
    ∃ (cost : ℕ) (d : NatState),cost≤14*h+1 ∧ BEval R rankDescent s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+3*h ∧ d.mem 35=route.rank ∧ placed B R (top+3*h) d.mem (d.mem 38) (encode route.focus) ∧
      rankStack B R (top+3*h) d.mem (d.mem 34) (route.parents++ps) ∧
      ∀j,j∉rankRegs → (j<top ∨ top+3*h≤j) → d.mem j=s.mem j) ∧ rankDescent.room

private def optionPlaced (B R top : ℕ) (s : NatState) (r : ℕ) : Table → Prop
  | none => s.mem r=0
  | some t => placed B R top s.mem (s.mem r) (encode t)

private def NativeRankSplitSpec : Prop :=
  (∀ (R B top n h : ℕ) (t : Node) (s : NatState), B<R → top+3*h+123*splitCost orderOps t n<R → t.count<R → n<R →
    Good orderOps h t → s.mem 6=top → s.mem 35=n → placed B R top s.mem (s.mem 38) (encode t) →
    let cut:=split orderOps t n
    ∃ (cost words : ℕ) (d : NatState),cost≤14*h+187*splitCost orderOps t n+6 ∧ words≤3*h+123*splitCost orderOps t n ∧
      BEval R nativeSplit s cost d ∧ d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧
      optionPlaced B R (top+words) d 40 cut.1 ∧ optionPlaced B R (top+words) d 41 cut.2 ∧
      Sound orderOps cut.1 ∧ Sound orderOps cut.2 ∧ optCount cut.1+optCount cut.2=t.count ∧
      ∀j,j∉splitRegisters → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧ nativeSplit.room

private def NativeOptionalAppendSpec : Prop :=
  (∀ (R B top l r dst : ℕ) (a b : Table) (s : NatState), 38≤l → l<64 → 38≤r → r<64 → 38≤dst → dst<64 →
    B<R → 128 ≤ top → top+41*joinCost a b<R → optCount a+optCount b<R → Sound orderOps a → Sound orderOps b →
    s.mem 6=top → optionPlaced B R top s l a → optionPlaced B R top s r b →
    ∃ (cost words : ℕ) (d : NatState),cost≤60*joinCost a b ∧ words≤41*joinCost a b ∧ BEval R (catCall l r dst) s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ optionPlaced B R (top+words) d dst (cat orderOps a b) ∧
      Sound orderOps (cat orderOps a b) ∧ ∀j,j∉callRegisters dst → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧
  (∀ (a b : Table), Sound orderOps a → Sound orderOps b → optCount (cat orderOps a b)=optCount a+optCount b) ∧
  (∀ (a b dst : ℕ),dst<64 → (catCall a b dst).room)

private def NativePersistentSpliceSpec : Prop :=
  (∀ (R B top i n : ℕ) (x repl : Table) (s : NatState), B<R → 128 ≤ top → top+spliceWords x repl i n<R →
    optCount x+optCount repl<R → i<R → n<R → Sound orderOps x → Sound orderOps repl → s.mem 6=top → s.mem 52=i → s.mem 53=n →
    optionPlaced B R top s 50 x → optionPlaced B R top s 51 repl →
    ∃ (cost words : ℕ) (d : NatState),cost ≤ spliceTicks x repl i n ∧ words ≤ spliceWords x repl i n ∧ BEval R nativeSplice s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ optionPlaced B R (top+words) d 54 (splice orderOps x i n repl) ∧
      Sound orderOps (splice orderOps x i n repl) ∧ optCount (splice orderOps x i n repl)≤optCount x+optCount repl ∧
      ∀j,j∉spliceRegisters → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧ nativeSplice.room


namespace NativeJoinArena
open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable RangeTree.RAM DynBrooks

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
private theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    refine ⟨row.old,row.lower.trans later,?_⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · refine ⟨row.old,row.lower.trans later,?_⟩
      intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
private theorem nodes_fit {B R top m p} (t : Bin) (h : placed B R top m p t) : below B t.raw.last := by
  induction t generalizing p with
  | tip k n => exact h.2.2.2.1
  | fork d a b ia ib => exact ib h.2.2.2.2
private theorem cached {B R top m p} (t : Bin) (h : placed B R top m p t) :
    m (p+8)=(parts t.raw.last).1 ∧ m (p+9)=(parts t.raw.last).2.1 ∧
    m (p+10)=(parts t.raw.last).2.2 ∧ m (p+11)=t.height ∧ m (p+12)=t.raw.entries.length := by
  cases t <;> exact ⟨h.2.2.1 8,h.2.2.1 9,h.2.2.1 10,h.2.2.1 11,h.2.2.1 12⟩
private theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
private theorem usable {B R top m p} (t : Bin) (h : placed B R top m p t) (fit : top≤R) :
    stored B R m p t.raw := by
  induction t generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,fitK,val⟩ := h
    exact ⟨lo,by omega,row 0,row 1,val,row 2,row 3,row 4,fitK⟩
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := h
    exact ⟨lo,by omega,row 0,row 1,row 2,row 3,row 4,nodes_fit a ha,ia ha,ib hb⟩
theorem parent_run (R B top l r ar : ℕ) (a b : Bin) (s : NatState)
    (Bfit : B<R) (dfit : ar<R) (space : top+13<R)
    (lfit : a.height<R) (counts : a.raw.entries.length+b.raw.entries.length<R)
    (la : placed B R top s.mem l a) (rb : placed B R top s.mem r b)
    (dst : s.mem 6=top) (left : s.mem 7=l) (right : s.mem 8=r) (degree : s.mem 9=ar) :
    ∃ t, BEval R parentCmd s 13 t ∧ t.input=s.input ∧ t.output=s.output ∧
        placed B R (top+13) t.mem top (.fork ar a b) ∧
        (∀ i, i<top ∨ top+13≤ i → t.mem i=s.mem i) := by
  have ⟨lbase,lhi⟩ := before a la
  have ⟨rbase,rhi⟩ := before b rb
  have ⟨atg,al,ay,ah,ac⟩ := cached a la
  have ⟨btg,bl,byy,bh,bc⟩ := cached b rb
  have ⟨af,ag,ai⟩ := nodes_fit a la
  have ⟨bf,bg,bi⟩ := nodes_fit b rb
  have regOK (i : ℕ) (lo : i<64) (bound : s.mem i<R) : SafeRead top s.mem (reg i) ∧ (reg i).small R s.mem :=
    ⟨by change i<top;omega,Or.inl lo,bound⟩
  have cellOK (i j p : ℕ) (lo : i<64) (base : s.mem i=p) (big : 128 ≤ p)
      (limit : p+13≤top) (off : j<13) (value : s.mem (p+j)<R) :
      SafeRead top s.mem (cell i j) ∧ (cell i j).small R s.mem := by
    simp [cell,pointer,SafeRead,Expr.small,Expr.eval,Op.nat,Outside,base,lo]
    omega
  have lsafe (i : ℕ) (off : i<13) (val : s.mem (l+i)<R) := cellOK 7 i l (by decide) left lbase lhi off val
  have rsafe (i : ℕ) (off : i<13) (val : s.mem (r+i)<R) := cellOK 8 i r (by decide) right rbase rhi off val
  have L8 := lsafe 8 (by decide) (by omega)
  have L9 := lsafe 9 (by decide) (by omega)
  have L10 := lsafe 10 (by decide) (by omega)
  have L11 := lsafe 11 (by decide) (by omega)
  have L12 := lsafe 12 (by decide) (by omega)
  have R8 := rsafe 8 (by decide) (by omega)
  have R9 := rsafe 9 (by decide) (by omega)
  have R10 := rsafe 10 (by decide) (by omega)
  have R12 := rsafe 12 (by decide) (by omega)
  have one : SafeRead top s.mem 1 ∧ Expr.small R s.mem 1 := ⟨trivial,by change 1<R;omega⟩
  have add {x y : Expr} (ox : SafeRead top s.mem x ∧ x.small R s.mem) (oy : SafeRead top s.mem y ∧ y.small R s.mem) :
      SafeRead top s.mem (x+y) ∧ (x+y).small R s.mem := ⟨⟨ox.1,oy.1⟩,ox.2,oy.2⟩
  have valid : ∀ e∈parentFields,SafeRead top s.mem e ∧ e.small R s.mem := by
    intro e h
    simp only [parentFields,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with z|z|z|z|z|z|z|z|z|z|z|z|z <;> subst e
    all_goals first | assumption | exact add L11 one | exact add L12 R12 | apply regOK _ (by decide) (by omega)
  obtain ⟨t,run,hin,hout,write⟩ := emit_run R top 6 0 parentFields s (by decide) dst (by omega) space valid
  have values : parentFields.map (Expr.eval s.mem)=(Bin.fork ar a b).fields l r := by
    simp [parentFields,Bin.fields,Bin.raw,Bin.height,Shape.last,Shape.entries,cell,pointer,Expr.eval,Op.nat,left,right,degree,atg,al,ay,ah,ac,btg,bl,byy,bc]
  simp only [Nat.add_zero,values] at write
  have len : ((Bin.fork ar a b).fields l r).length=13 := by rfl
  have outside (i : ℕ) (hi : i<top ∨ top+13≤ i) : t.mem i=s.mem i := by
    rw [write]
    rcases hi with lo|hi
    · simp [extend,show ¬(top≤ i) by omega]
    · simp [extend,show top≤ i by omega,List.getElem?_eq_none (by omega : ((Bin.fork ar a b).fields l r).length ≤ i-top)]
  have row (i : Fin 13) : t.mem (top+i)=((Bin.fork ar a b).fields l r)[i.val]! := by
    have lim : i.val < ((Bin.fork ar a b).fields l r).length := by rw [len];exact i.isLt
    simp [write,extend,lim]
  have tl : t.mem (top+5)=l := row 5
  have tr : t.mem (top+6)=r := row 6
  refine ⟨t,run,hin,hout,⟨by omega,by omega,?_,?_,?_⟩,outside⟩
  · have cut:=cursorBound a la
    refine ⟨fun h=>False.elim ((Nat.not_lt_of_ge cut) h),cut.trans (by omega),?_⟩
    rw [tl,tr];exact row
  · rw [tl];exact monotonePlaced a la (by omega) (fun i _ hi => outside i (Or.inl hi))
  · rw [tr];exact monotonePlaced b rb (by omega) (fun i _ hi => outside i (Or.inl hi))

end NativeJoinArena

namespace NativeJoinNodes

open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM


private theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    refine ⟨row.old,row.lower.trans later,?_⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · refine ⟨row.old,row.lower.trans later,?_⟩
      intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
private theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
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

private theorem construct (B R top left right ar : ℕ) (s : NatState) (a b : Bin)
    (_lo : 11≤left) (li : left<64) (ro : 11≤right) (ri : right<64) (bf : B<R) (df : ar<R) (free : top+13<R)
    (ah : a.height<R) (width : a.raw.entries.length+b.raw.entries.length<R) (base : s.mem 6=top)
    (l : placed B R top s.mem (s.mem left) a) (r : placed B R top s.mem (s.mem right) b) :
    ∃d, Constructed B R top 1 18 (combineCall left right ar) s d (.fork ar a b) := by
  obtain ⟨lp,ls⟩ := before a l
  obtain ⟨rp,rs⟩ := before b r
  let s1 := s.put 7 (s.mem left)
  let s2 := s1.put 8 (s1.mem right)
  let s3 := s2.put 9 ar
  have right1 : s1.mem right=s.mem right := by simp [s1,NatState.put,Function.update_of_ne (by omega : right≠7)]
  have prepFrame (j : ℕ) (n7 : j≠7) (n8 : j≠8) (n9 : j≠9) : s3.mem j=s.mem j := by
    simp [s3,s2,s1,NatState.put,Function.update_of_ne,n7,n8,n9]
  have heap (j : ℕ) (g : 128≤j) (_ : j<top) : s3.mem j=s.mem j := prepFrame j (by omega) (by omega) (by omega)
  have pl := monotonePlaced a l le_rfl heap
  have pr := monotonePlaced b r le_rfl heap
  have c := NativeJoinArena.parent_run R B top (s.mem left) (s.mem right) ar a b s3 bf df free ah width pl pr
    ((prepFrame 6 (by decide) (by decide) (by decide)).trans base)
    (by simp [s3,s2,s1,NatState.put]) (by simp [s3,s2,NatState.put,right1]) (by simp [s3,NatState.put])
  obtain ⟨u,actual,ins,outs,record,old⟩ := c
  have cursor : u.mem 6=top := (old 6 (Or.inl (by omega))).trans ((prepFrame 6 (by decide) (by decide) (by decide)).trans base)
  let u1 := u.put 14 (u.mem 6)
  let d := u1.put 6 (u1.mem 6+13)
  have u6 : u1.mem 6=top := by simp [u1,NatState.put,cursor]
  have endCursor : d.mem 6=top+13 := by simp [d,NatState.put,u6]
  have outRoot : d.mem 14=top := by simp [d,u1,NatState.put,cursor]
  have tailFrame (j : ℕ) (n6 : j≠6) (n14 : j≠14) : d.mem j=u.mem j := by
    simp [d,u1,NatState.put,Function.update_of_ne,n6,n14]
  have placement : placed B R (top+13) d.mem top (.fork ar a b) :=
    monotonePlaced _ record le_rfl (fun j hj _ => tailFrame j (by omega) (by omega))
  have do1 : BEval R (.set 7 (reg left)) s 1 s1 := .set ⟨Or.inl li,by omega⟩
  have do2 : BEval R (.set 8 (reg right)) s1 1 s2 := .set ⟨Or.inl ri,by rw [right1]; omega⟩
  have do3 : BEval R (.set 9 (.lit ar)) s2 1 s3 := .set df
  have do4 : BEval R (.set 14 (reg 6)) u 1 u1 := .set ⟨Or.inl (by decide),by rw [cursor]; omega⟩
  have do5 : BEval R (.set 6 (reg 6+13)) u1 1 d :=
    .set ⟨⟨Or.inl (by decide),by rw [u6]; omega⟩,by change 13<R; omega⟩
  have exec : BEval R (combineCall left right ar) s 18 d := .seq do1 (.seq do2 (.seq do3 (.seq actual (.seq do4 do5))))
  refine ⟨d,exec,ins,outs,by simpa using endCursor,by simpa using outRoot,?_,?_⟩
  · simpa only [Nat.mul_one,outRoot] using placement
  · intro j no fr
    simp only [joinRegisters,Finset.mem_insert,Finset.mem_singleton] at no
    rw [tailFrame j (by omega) (by omega),(old j (by simpa using fr))]
    exact prepFrame j (by omega) (by omega) (by omega)

private theorem constructThree (B R top : ℕ) (s : NatState) (a b c : Bin) (bf : B<R) (degree : 3<R)
    (free : top+26<R) (ah : a.height<R) (bh : b.height<R) (length : a.raw.entries.length+b.raw.entries.length+c.raw.entries.length<R)
    (base : s.mem 6=top) (la : placed B R top s.mem (s.mem 11) a) (lb : placed B R top s.mem (s.mem 12) b)
    (lc : placed B R top s.mem (s.mem 13) c) : ∃d,Constructed B R top 2 36 tripleCall s d (.fork 3 a (.fork 2 b c)) := by
  obtain ⟨u,first⟩ := construct B R top 12 13 2 s b c (by decide) (by decide) (by decide) (by decide)
    bf (by omega) (by omega) bh (by omega) base lb lc
  have raw : (.fork 2 b c : Bin).raw.entries.length=b.raw.entries.length+c.raw.entries.length := by simp [Bin.raw,Shape.entries]
  have large := before a la
  have was (j : ℕ) (g : 128≤j) (sm : j<top) : u.mem j=s.mem j := first.frame j
    (by simp only [joinRegisters,Finset.mem_insert,Finset.mem_singleton]; omega) (Or.inl sm)
  have left : u.mem 11=s.mem 11 := first.frame 11 (by decide) (Or.inl (by omega))
  have a2 : placed B R (top+13) u.mem (u.mem 11) a := by
    rw [left]; exact monotonePlaced a la (by omega) was
  have bc : placed B R (top+13) u.mem (u.mem 14) (.fork 2 b c) := by simpa using first.layout
  obtain ⟨d,second⟩ := construct B R (top+13) 11 14 3 u a (.fork 2 b c) (by decide) (by decide) (by decide) (by decide)
    bf degree (by omega) ah (by rw [raw]; omega) (by simpa using first.cursor) a2 bc
  refine ⟨d,.seq first.trace second.trace,second.input.trans first.input,second.output.trans first.output,?_,?_,?_,?_⟩
  · have x := second.cursor; omega
  · have x := second.root; omega
  · have eq : top+13+13*1=top+13*2 := by omega
    simpa only [eq] using second.layout
  · intro j no outside
    exact (second.frame j no (by omega)).trans (first.frame j no (by omega))

theorem checked : NativeBalancedNodesSpec := by
  refine ⟨encoding,fun _ _ g => labels g,construct,constructThree,?_,?_⟩ <;>
    dsimp [pairCall,tripleCall,combineCall,parentCmd,parentFields,emitFields,cell,pointer,Cmd.room,Expr.need] <;>
    repeat' apply And.intro
  all_goals decide
end NativeJoinNodes

namespace NativeJoinDescent

open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM


private theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    refine ⟨row.old,row.lower.trans later,?_⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · refine ⟨row.old,row.lower.trans later,?_⟩
      intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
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

theorem checked : NativeSpineDescentSpec := by
  refine ⟨fun rev R B top f h tree parents s => loop (R:=R) (B:=B) rev f top h tree parents s,?_⟩
  intro rev
  cases rev <;> dsimp [descend,descendBody,descendChild,cell,pointer,Cmd.room,Expr.need] <;> repeat' apply And.intro
  all_goals decide
end NativeJoinDescent

namespace NativeJoinActions

open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM


private theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    refine ⟨row.old,row.lower.trans later,?_⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · refine ⟨row.old,row.lower.trans later,?_⟩
      intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
private theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩

private def means (B R top : ℕ) (m : ℕ → ℕ) (p : ℕ) : PointerSlot → Prop
  | .unused => True | .nil => p=0 | .tree a => placed B R top m p a
private theorem atReg (B R top : ℕ) (m : ℕ → ℕ) (r : ℕ) (x : PointerSlot) :
    slotHolds B R top m r x ↔ means B R top m (m r) x := by cases x <;> rfl
private theorem transport {B R top later m m' p} (v : PointerSlot) (ok : means B R top m p v) (le : top≤later)
    (same : ∀j,128 ≤ j → j<top → m' j=m j) : means B R later m' p v := by
  cases v with
  | unused => trivial
  | nil => exact ok
  | tree a => exact monotonePlaced _ ok le same
private theorem transferTable {B R top later s u T} (ht : TableHolds B R top s T) (le : top≤later)
    (regs : ∀j,20≤j → j<64 → u.mem j=s.mem j) (heap : ∀j,128 ≤ j → j<top → u.mem j=s.mem j) : TableHolds B R later u T := by
  intro j jlo jhi
  apply (atReg ..).2
  rw [regs j jlo jhi]
  exact transport _ ((atReg ..).1 (ht j jlo jhi)) le heap
private theorem assignSlot {B R top s T} (ht : TableHolds B R top s T) (dst v : ℕ) (dh : dst<64)
    (x : PointerSlot) (value : means B R top s.mem v x) :
    TableHolds B R top (s.put dst v) (Function.update T dst x) := by
  have heap (j : ℕ) (hj : 128 ≤ j) (_ : j<top) : (s.put dst v).mem j=s.mem j := by
    simp [NatState.put,Function.update_of_ne (by omega : j≠dst)]
  intro j jl jh
  apply (atReg ..).2
  by_cases e : j=dst
  · subst j;rw [Function.update_self,show (s.put dst v).mem dst=v by simp [NatState.put]];exact transport x value le_rfl heap
  · rw [Function.update_of_ne e,show (s.put dst v).mem j=s.mem j by simp [NatState.put,Function.update_of_ne e]]
    exact transport _ ((atReg ..).1 (ht j jl jh)) le_rfl heap
private theorem notJoin (j : ℕ) (hj : 20≤j) : j∉joinRegisters := by simp [joinRegisters];omega

private theorem action {R B top : ℕ} (T : PointerTable) (i : NodeAction) (s : NatState) (bf : B<R) (big : 128 ≤ top)
    (cap : top+i.words<R) (free : s.mem 6=top) (ht : TableHolds B R top s T) (valid : i.valid R T) :
    ∃ d : NatState, BEval R i.emit s i.ticks d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+i.words ∧ TableHolds B R (top+i.words) d (i.next T) ∧
      ∀j,j∉joinRegisters → j≠i.dest → (j<top ∨ top+i.words≤j) → d.mem j=s.mem j := by
  cases i with
  | link a b ar dst =>
    obtain ⟨⟨dl,dh⟩,⟨al,ah⟩,⟨bl,bh⟩,arf,x,y,hx,hy,height,count⟩ := valid
    change 20≤dst at dl
    change dst<64 at dh
    change top+13<R at cap
    have xp : placed B R top s.mem (s.mem a) x := by simpa [hx,slotHolds] using ht a al ah
    have yp : placed B R top s.mem (s.mem b) y := by simpa [hy,slotHolds] using ht b bl bh
    obtain ⟨u,build⟩ := NativeJoinNodes.checked.2.2.1 B R top a b ar s x y (by omega) ah (by omega) bh bf arf cap height count free xp yp
    have ht' : TableHolds B R (top+13) u T := transferTable ht (by omega)
      (fun j jl jh => build.frame j (notJoin j jl) (Or.inl (by omega)))
      (fun j jl jh => build.frame j (notJoin j (by omega)) (Or.inl jh))
    let d := u.put dst (u.mem 14)
    have read : (reg 14).small R u.mem := ⟨Or.inl (by decide),by have h:=build.root;simpa using h ▸ (show top<R by omega)⟩
    have put : BEval R (.set dst (reg 14)) u 1 d := .set read
    refine ⟨d,.seq build.trace put,build.input,build.output,?_,?_,?_⟩
    · change (u.put dst (u.mem 14)).mem 6=top+13
      rw [show (u.put dst (u.mem 14)).mem 6=u.mem 6 by simp [NatState.put,Function.update_of_ne (by omega : 6≠dst)]]
      simpa using build.cursor
    · simpa [NodeAction.next,NodeAction.dest,NodeAction.words,hx,hy,d] using
        assignSlot ht' dst (u.mem 14) dh (.tree (.fork ar x y)) build.layout
    · intro j nr ne bound
      change j≠dst at ne
      exact (show d.mem j=u.mem j by simp [d,NatState.put,Function.update_of_ne ne]).trans (build.frame j nr bound)
  | move a dst =>
    obtain ⟨⟨dl,dh⟩,⟨al,ah⟩,known⟩ := valid
    change 20≤dst at dl
    change dst<64 at dh
    have v := (atReg ..).1 (ht a al ah)
    have fits : s.mem a<R := by
      rcases known with nil|⟨x,hx⟩
      · rw [nil] at v;change s.mem a=0 at v;change top+0<R at cap;omega
      · rw [hx] at v;have endp := (before x v).2;change top+0<R at cap;omega
    let d := s.put dst (s.mem a)
    refine ⟨d,.set ⟨Or.inl ah,fits⟩,rfl,rfl,?_,?_,?_⟩
    · change (s.put dst (s.mem a)).mem 6=top+0; simpa [NatState.put,Function.update_of_ne (by omega : 6≠dst)] using free
    · exact assignSlot ht dst (s.mem a) dh (T a) v
    · intro j _ ne _;change j≠dst at ne;simp [d,NatState.put,Function.update_of_ne ne]
  | clear dst =>
    obtain ⟨⟨dl,dh⟩,_⟩ := valid
    change 20≤dst at dl
    change dst<64 at dh
    change top+0<R at cap
    let d := s.put dst 0
    refine ⟨d,.set (by change 0<R;omega),rfl,rfl,?_,?_,?_⟩
    · change (s.put dst 0).mem 6=top+0;simpa [NatState.put,Function.update_of_ne (by omega : 6≠dst)] using free
    · exact assignSlot ht dst 0 dh .nil rfl
    · intro j _ ne _;change j≠dst at ne;simp [d,NatState.put,Function.update_of_ne ne]

private theorem compile {R B : ℕ} (prog : List NodeAction) (top : ℕ) (T : PointerTable) (s : NatState)
    (bf : B<R) (big : 128 ≤ top) (cap : top+(prog.map NodeAction.words).sum<R) (free : s.mem 6=top)
    (ht : TableHolds B R top s T) (valid : Assembly.valid R T prog) :
    ∃ d : NatState, BEval R (Assembly.emit prog) s (prog.map NodeAction.ticks).sum d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+(prog.map NodeAction.words).sum ∧ TableHolds B R (top+(prog.map NodeAction.words).sum) d (Assembly.run T prog) ∧
      ∀j,j∉joinRegisters → j∉prog.map NodeAction.dest → (j<top ∨ top+(prog.map NodeAction.words).sum≤j) → d.mem j=s.mem j := by
  induction prog generalizing top T s with
  | nil => exact ⟨s,.skip _,rfl,rfl,free,ht,fun _ _ _ _ => rfl⟩
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons] at cap ⊢
    obtain ⟨u,first,ui,uo,u6,ut,uf⟩ := action T i s bf big (by omega) free ht valid.1
    obtain ⟨d,tail,di,do',d6,dt,df⟩ := ih (top+i.words) (i.next T) u (by omega) (by omega) u6 ut valid.2
    refine ⟨d,.seq first tail,di.trans ui,do'.trans uo,by simpa [Nat.add_assoc] using d6,by simpa [Assembly.run,Nat.add_assoc] using dt,?_⟩
    intro j nr nj range
    simp only [List.mem_cons,not_or] at nj
    exact (df _ nr nj.2 (by omega)).trans (uf _ nr nj.1 (by omega))
private theorem static {prog : List NodeAction} (ok : Assembly.room prog) : (Assembly.emit prog).room := by
  induction prog with
  | nil => trivial
  | cons i is ih =>
    refine ⟨?_,ih ok.2⟩
    obtain ⟨dst,src⟩ := ok.1
    cases i with
    | link a b ar dst' =>
      change dst'<64 at dst;change a<64 ∧ b<64 at src
      dsimp [NodeAction.emit,combineCall,parentCmd,parentFields,emitFields,cell,pointer,Cmd.room,Expr.need]
      repeat' apply And.intro
      all_goals first | assumption | decide
    | move a dst' => exact ⟨dst,by change 64+1≤128;decide⟩
    | clear dst' => exact ⟨dst,by decide⟩

theorem checked : NativeSignatureAssemblySpec := by
  exact ⟨fun R B top T prog s => compile (R:=R) (B:=B) prog top T s,fun _ => static⟩
end NativeJoinActions

namespace NativeJoinRebalance

open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM

private def initial (a : Sides) (z : Fragment) (r : ℕ) : PointerSlot :=
  if r=20 then match z with | .one x | .two x _ => .tree (encode x)
  else if r=21 then match z with | .one _ => .nil | .two _ y => .tree (encode y)
  else if r=26 then match a with | .one x | .two x _ => .tree (encode x)
  else if r=27 then match a with | .one _ => .unused | .two _ y => .tree (encode y)
  else .unused

private theorem tracked {B R top s} (a : Sides) (z : Fragment) (sa : sidesPlaced B R top s a)
    (sz : packPlaced B R top s z) : TableHolds B R top s (initial a z) := by
  intro r _ _
  by_cases a20 : r=20
  · subst r;cases z <;> exact sz.1
  by_cases a21 : r=21
  · subst r;cases z <;> exact sz.2
  by_cases a26 : r=26
  · subst r;cases a with | one x => exact sa | two x y => exact sa.1
  by_cases a27 : r=27
  · subst r;cases a with | one x => trivial | two x y => exact sa.2
  simp [initial,a20,a21,a26,a27,slotHolds]

private def trackedPack (T : PointerTable) : Fragment → Prop
  | .one x => T 20=.tree (encode x) ∧ T 21=.nil
  | .two x y => T 20=.tree (encode x) ∧ T 21=.tree (encode y)
private theorem outputs (rev : Bool) (a : Sides) (z : Fragment) :
    trackedPack (Assembly.run (initial a z) (mergePlan rev a.isTwo (fragTwo z))) (merged rev a z) := by
  cases rev <;> cases a <;> cases z <;> exact ⟨rfl,rfl⟩
private theorem correct {B R top s T} (z : Fragment) (v : TableHolds B R top s T) (p : trackedPack T z) : packPlaced B R top s z := by
  have t := v 20 (by decide) (by decide)
  have u := v 21 (by decide) (by decide)
  cases z <;> rw [p.1] at t <;> rw [p.2] at u <;> exact ⟨t,u⟩
private theorem logical {h} (rev : Bool) (a : Sides) (z : Fragment) (g : a.good h) (p : z.good orderOps h) :
    (merged rev a z).good orderOps (h+1) ∧ fragWeight (merged rev a z)=a.weight+fragWeight z := by
  cases a <;> cases z <;> cases rev <;> simp only [Sides.good,Pack.good] at g p <;>
    constructor
  all_goals first | exact Good.two g p | exact Good.two p g | exact Good.three g p.1 p.2 |
    exact Good.three p.2 p.1 g | exact Good.three g.1 g.2 p | exact Good.three p g.2 g.1 |
    exact ⟨Good.two g.1 g.2,Good.two p.1 p.2⟩ | exact ⟨Good.two g.2 g.1,Good.two p.2 p.1⟩ |
    simp [merged,pairAt,tripleAt,fragWeight,Sides.weight,pair,triple,Tree.count] <;> omega
private theorem fits {R h} (rev : Bool) (a : Sides) (z : Fragment) (deg : 3<R) (height : h<R)
    (width : a.weight+fragWeight z<R) (ag : a.good h) (zg : z.good orderOps h) :
    Assembly.valid R (initial a z) (mergePlan rev a.isTwo (fragTwo z)) := by
  cases a with
  | one a =>
    cases z with
    | one z =>
      obtain ⟨ha,_,wa⟩ := NativeJoinNodes.checked.2.1 h a ag
      obtain ⟨hz,_,wz⟩ := NativeJoinNodes.checked.2.1 h z zg
      change a.count + (z.count) < R at width
      cases rev <;> simp [Sides.isTwo,fragTwo,mergePlan,pairAction,Assembly.valid,NodeAction.valid,NodeAction.dest,
        initial,ha,wa, hz,wz] <;> omega
    | two z y =>
      obtain ⟨ha,_,wa⟩ := NativeJoinNodes.checked.2.1 h a ag
      obtain ⟨hz,_,wz⟩ := NativeJoinNodes.checked.2.1 h z zg.1
      obtain ⟨hy,_,wy⟩ := NativeJoinNodes.checked.2.1 h y zg.2
      change a.count + (z.count + y.count) < R at width
      cases rev <;> simp [Sides.isTwo,fragTwo,mergePlan,tripleActions,Assembly.valid,NodeAction.valid,NodeAction.dest,
        NodeAction.next,initial,Function.update,Bin.raw,Shape.entries,ha,wa, hz,wz, hy,wy] <;> omega
  | two a b =>
    cases z with
    | one z =>
      obtain ⟨ha,_,wa⟩ := NativeJoinNodes.checked.2.1 h a ag.1
      obtain ⟨hb,_,wb⟩ := NativeJoinNodes.checked.2.1 h b ag.2
      obtain ⟨hz,_,wz⟩ := NativeJoinNodes.checked.2.1 h z zg
      change a.count + b.count + (z.count) < R at width
      cases rev <;> simp [Sides.isTwo,fragTwo,mergePlan,tripleActions,Assembly.valid,NodeAction.valid,NodeAction.dest,
        NodeAction.next,initial,Function.update,Bin.raw,Shape.entries,ha,wa, hb,wb, hz,wz] <;> omega
    | two z y =>
      obtain ⟨ha,_,wa⟩ := NativeJoinNodes.checked.2.1 h a ag.1
      obtain ⟨hb,_,wb⟩ := NativeJoinNodes.checked.2.1 h b ag.2
      obtain ⟨hz,_,wz⟩ := NativeJoinNodes.checked.2.1 h z zg.1
      obtain ⟨hy,_,wy⟩ := NativeJoinNodes.checked.2.1 h y zg.2
      change a.count + b.count + (z.count + y.count) < R at width
      cases rev <;> simp [Sides.isTwo,fragTwo,mergePlan,pairAction,Assembly.valid,NodeAction.valid,NodeAction.dest,
        NodeAction.next,initial,Function.update,ha,wa, hb,wb, hz,wz, hy,wy] <;> omega

private theorem budget (rev ar two : Bool) :
    ((mergePlan rev ar two).map NodeAction.words).sum≤26 ∧ ((mergePlan rev ar two).map NodeAction.ticks).sum≤39 ∧
      Assembly.room (mergePlan rev ar two) := by
  cases rev <;> cases ar <;> cases two <;> dsimp [mergePlan,pairAction,tripleActions,Assembly.room,NodeAction.dest,NodeAction.words,NodeAction.ticks] <;> decide
private theorem untouched {j : ℕ} (nr : j∉mergeRegs) (rev ar two : Bool) :
    j∉joinRegisters ∧ j∉(mergePlan rev ar two).map NodeAction.dest := by
  cases rev <;> cases ar <;> cases two <;>
    simp [mergeRegs,joinRegisters,mergePlan,pairAction,tripleActions,NodeAction.dest] at * <;> tauto
private theorem enough {B R top s} (z : Fragment) (p : packPlaced B R top s z) : 128 ≤ top := by
  have start (t : Bin) (ok : placed B R top s.mem (s.mem 20) t) : 128 ≤ top := by
    cases t <;> obtain ⟨hb,he,_⟩ := ok <;> omega
  cases z <;> exact start _ p.1

theorem checked : NativeSpineRebalanceSpec := by
  refine ⟨?_,fun rev three two => NativeJoinActions.checked.2 _ (budget rev three two).2.2⟩
  intro rev R B top h a z s bf cap height width ag zg free side pack
  have big := enough z pack
  obtain ⟨words,ticks,_⟩ := budget rev a.isTwo (fragTwo z)
  obtain ⟨d,run,di,do',d6,table,frame⟩ := NativeJoinActions.checked.1 R B top (initial a z) (mergePlan rev a.isTwo (fragTwo z)) s
    bf big (by omega) free (tracked a z side pack) (fits rev a z (by omega) height width ag zg)
  obtain ⟨g,n⟩ := logical rev a z ag zg
  refine ⟨_,_,d,ticks,words,run,di,do',d6,correct _ table (outputs rev a z),g,n,?_⟩
  intro j nr range
  obtain ⟨nj,nd⟩ := untouched nr rev a.isTwo (fragTwo z)
  exact frame j nj nd range
end NativeJoinRebalance


open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM


private theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    refine ⟨row.old,row.lower.trans later,?_⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · refine ⟨row.old,row.lower.trans later,?_⟩
      intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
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


private def Reads (B R top : ℕ) (s : NatState) (e : Expr) (x : Bin) : Prop :=
  e.small R s.mem ∧ placed B R top s.mem (e.eval s.mem) x
private theorem forkReads {B R top ar l r} (s : NatState) (cap : top<R)
    (root : placed B R top s.mem (s.mem 22) (.fork ar l r)) :
    Reads B R top s (cell 22 5) l ∧ Reads B R top s (cell 22 6) r := by
  obtain ⟨hb,he,_,hl,hr⟩ := root
  have llim := (before _ hl).2;have rlim := (before _ hr).2
  refine ⟨⟨?_,hl⟩,⟨?_,hr⟩⟩
  · exact ⟨⟨⟨Or.inl (by decide),by omega⟩,by change 5<R;omega⟩,Or.inr (by change 128 ≤ s.mem 22+5;omega),by change s.mem (s.mem 22+5)<R;omega⟩
  · exact ⟨⟨⟨Or.inl (by decide),by omega⟩,by change 6<R;omega⟩,Or.inr (by change 128 ≤ s.mem 22+6;omega),by change s.mem (s.mem 22+6)<R;omega⟩
private theorem subReads {B R top ar x l r} (s : NatState) (cap : top<R)
    (root : placed B R top s.mem (s.mem 22) (.fork ar x (.fork 2 l r))) :
    Reads B R top s (.load (cell 22 6+5)) l ∧ Reads B R top s (.load (cell 22 6+6)) r := by
  have middle := (forkReads s cap root).2
  obtain ⟨sm,hb,he,_,hl,hr⟩ := middle
  have llim := (before _ hl).2;have rlim := (before _ hr).2
  change s.mem (s.mem (s.mem 22+6)+5)+13≤top at llim
  change s.mem (s.mem (s.mem 22+6)+6)+13≤top at rlim
  change 128 ≤ s.mem (s.mem 22+6) at hb
  change s.mem (s.mem 22+6)+13≤top at he
  refine ⟨⟨?_,hl⟩,⟨?_,hr⟩⟩
  · exact ⟨⟨sm,by change 5<R;omega⟩,Or.inr (by change 128 ≤ s.mem (s.mem 22+6)+5;omega),by change s.mem (s.mem (s.mem 22+6)+5)<R;omega⟩
  · exact ⟨⟨sm,by change 6<R;omega⟩,Or.inr (by change 128 ≤ s.mem (s.mem 22+6)+6;omega),by change s.mem (s.mem (s.mem 22+6)+6)<R;omega⟩
private def readable (B R top : ℕ) (s : NatState) (rev : Bool) : Sides → Prop
  | .one a => Reads B R top s (firstSibling rev false) (encode a)
  | .two a b => Reads B R top s (firstSibling rev true) (encode a) ∧ Reads B R top s middleSibling (encode b)
private theorem sideReads {h B R top} (rev : Bool) (tree : Node) (ok : Good orderOps (h+1) tree)
    (s : NatState) (cap : top<R) (root : placed B R top s.mem (s.mem 22) (encode tree)) : readable B R top s rev (siblings rev tree) := by
  cases ok with
  | @two _ a b ag bg =>
    have v := forkReads (l:=encode a) (r:=encode b) s cap root
    cases rev with | false => exact v.1 | true => exact v.2
  | @three _ a b c ag bg cg =>
    have v := forkReads (l:=encode a) (r:=.fork 2 (encode b) (encode c)) s cap root
    have w := subReads (x:=encode a) (l:=encode b) (r:=encode c) s cap root
    cases rev with | false => exact ⟨v.1,w.1⟩ | true => exact ⟨w.2,w.1⟩

private theorem writeRead {R B top : ℕ} (s : NatState) (r : ℕ) (rh : r<64) (e : Expr) (x : Bin) (read : Reads B R top s e x) :
    ∃d : NatState,BEval R (.set r e) s 1 d ∧ d.input=s.input ∧ d.output=s.output ∧ placed B R top d.mem (d.mem r) x ∧
      ∀j,j≠r → d.mem j=s.mem j := by
  let d := s.put r (e.eval s.mem)
  have keep (j : ℕ) (nr : j≠r) : d.mem j=s.mem j := by simp [d,NatState.put,Function.update_of_ne nr]
  refine ⟨d,.set read.1,rfl,rfl,?_,keep⟩
  rw [show d.mem r=e.eval s.mem by simp [d,NatState.put]]
  exact monotonePlaced _ read.2 le_rfl (fun j hj _ => keep j (by omega))

private theorem gatherRun {h R B top} (rev : Bool) (tree : Node) (ok : Good orderOps (h+1) tree) (s : NatState)
    (cap : top<R) (root : placed B R top s.mem (s.mem 22) (encode tree)) :
    ∃ (cost : ℕ) (d : NatState),cost≤2 ∧ BEval R (gather rev (siblings rev tree).isTwo) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      sidesPlaced B R top d (siblings rev tree) ∧ ∀j,j≠26 → j≠27 → d.mem j=s.mem j := by
  have rs := sideReads rev tree ok s cap root
  generalize e : siblings rev tree = sides at rs ⊢
  cases sides with
  | one a =>
    obtain ⟨u,run,ui,uo,pl,frame⟩ := writeRead s 26 (by decide) _ _ rs
    exact ⟨1,u,by decide,run,ui,uo,pl,fun j h _ => frame j h⟩
  | two a b =>
    obtain ⟨u,left,ui,uo,pl,frame⟩ := writeRead s 26 (by decide) _ _ rs.1
    have old : placed B R top u.mem (u.mem 22) (encode tree) := by
      rw [frame 22 (by decide)];exact monotonePlaced _ root le_rfl (fun j hj _ => frame j (by omega))
    have mid := sideReads rev tree ok u cap old
    rw [e] at mid
    obtain ⟨d,right,di,do',pr,rest⟩ := writeRead u 27 (by decide) _ _ mid.2
    refine ⟨2,d,by decide,.seq left right,di.trans ui,do'.trans uo,⟨?_,pr⟩,fun j n26 n27 => (rest j n27).trans (frame j n26)⟩
    rw [rest 26 (by decide)]
    exact monotonePlaced _ pl le_rfl (fun j hj _ => rest j (by omega))

private theorem keepPack {R B top later s d} (z : Fragment) (p : packPlaced B R top s z) (le : top≤later)
    (r20 : d.mem 20=s.mem 20) (r21 : d.mem 21=s.mem 21) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : packPlaced B R later d z := by
  cases z with
  | one x =>
    refine ⟨?_,r21.trans p.2⟩
    rw [r20];exact monotonePlaced _ p.1 le heap
  | two x y =>
    refine ⟨?_,?_⟩
    · rw [r20];exact monotonePlaced _ p.1 le heap
    · rw [r21];exact monotonePlaced _ p.2 le heap
private theorem siblingsGood {h} (rev : Bool) (x : Node) (ok : Good orderOps (h+1) x) : (siblings rev x).good h := by
  cases ok <;> cases rev <;> first | assumption | exact ⟨by assumption,by assumption⟩
private theorem readFlag {B R top s} (z : Fragment) (p : packPlaced B R top s z) (cap : top<R) :
    (reg 21).small R s.mem ∧ (0<s.mem 21 ↔ fragTwo z=true) := by
  cases z with
  | one x => have hz := p.2;change s.mem 21=0 at hz;exact ⟨⟨Or.inl (by decide),by omega⟩,by simp [hz,fragTwo]⟩
  | two x y =>
    have hb := before _ p.2;exact ⟨⟨Or.inl (by decide),by omega⟩,by simp [fragTwo];omega⟩

private theorem branch {R B top h} (rev : Bool) (tree : Node) (z : Fragment) (s : NatState) (bf : B<R) (cap : top+26<R)
    (height : h<R) (width : (siblings rev tree).weight+fragWeight z<R) (ok : Good orderOps (h+1) tree)
    (zg : z.good orderOps h) (free : s.mem 6=top) (root : placed B R top s.mem (s.mem 22) (encode tree))
    (pack : packPlaced B R top s z) :
    ∃ (cost words : ℕ) (d : NatState),cost≤42 ∧ words≤26 ∧ BEval R (rebuildBranch rev (siblings rev tree).isTwo) s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ packPlaced B R (top+words) d (merged rev (siblings rev tree) z) ∧
      (merged rev (siblings rev tree) z).good orderOps (h+1) ∧ fragWeight (merged rev (siblings rev tree) z)=(siblings rev tree).weight+fragWeight z ∧
      ∀j,j∉mergeRegs → j≠26 → j≠27 → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  obtain ⟨n,u,nt,gath,ui,uo,side,keep⟩ := gatherRun rev tree ok s (by omega) root
  have p := keepPack z pack le_rfl (keep 20 (by decide) (by decide)) (keep 21 (by decide) (by decide))
    (fun j hj _ => keep j (by omega) (by omega))
  obtain ⟨m,words,d,mt,wt,act,di,do',d6,pl,g,len,frame⟩ := NativeJoinRebalance.checked.1 rev R B top h _ z u
    bf cap height width (siblingsGood rev tree ok) zg ((keep 6 (by decide) (by decide)).trans free) side p
  obtain ⟨sm,flag⟩ := readFlag z p (by omega)
  let ar := (siblings rev tree).isTwo
  have sel : BEval R (.ifLt 0 (reg 21) (Assembly.emit (mergePlan rev ar true)) (Assembly.emit (mergePlan rev ar false))) u (1+m) d := by
    change BEval _ (Assembly.emit (mergePlan rev ar (fragTwo z))) _ _ _ at act
    cases e : fragTwo z with
    | false => rw [e] at act flag;exact .no ⟨by change 0<R;omega,sm⟩ (by change u.mem 21≤0;simp at flag;omega) act
    | true => rw [e] at act flag;exact .yes ⟨by change 0<R;omega,sm⟩ (flag.mpr rfl) act
  exact ⟨_,words,d,by omega,wt,.seq gath sel,di.trans ui,do'.trans uo,d6,pl,g,len,
    fun j nr n26 n27 range => (frame j nr range).trans (keep j n26 n27)⟩

private theorem degreeRead {R B top deg a b} (s : NatState) (cap : top<R) (df : deg<R)
    (root : placed B R top s.mem (s.mem 22) (.fork deg a b)) :
    (cell 22 7).small R s.mem ∧ (cell 22 7).eval s.mem=deg := by
  obtain ⟨hb,he,fields,_⟩ := root
  have at7 : s.mem (s.mem 22+7)=deg := fields 7
  exact ⟨⟨⟨⟨Or.inl (by decide),by omega⟩,by change 7<R;omega⟩,Or.inr (by change 128 ≤ s.mem 22+7;omega),
    by change s.mem (s.mem 22+7)<R;omega⟩,at7⟩
private theorem degree {R B top h} (rev : Bool) (tree : Node) (ok : Good orderOps (h+1) tree)
    (s : NatState) (cap : top<R) (root : placed B R top s.mem (s.mem 22) (encode tree)) :
    (cell 22 7).small R s.mem ∧ (cell 22 7).eval s.mem=(if (siblings rev tree).isTwo then 3 else 2) := by
  have g := before _ root
  cases ok with
  | @two _ a b ag bg => exact degreeRead (deg:=2) (a:=encode a) (b:=encode b) s cap (by omega) root
  | @three _ a b c ag bg cg => exact degreeRead (deg:=3) (a:=encode a) (b:=.fork 2 (encode b) (encode c)) s cap (by omega) root

private theorem unroll {R B top h} (rev : Bool) (tree : Node) (parents : List Node) (z : Fragment) (s : NatState)
    (bf : B<R) (cap : top+26<R) (height : h<R) (width : (siblings rev tree).weight+fragWeight z<R)
    (ok : Good orderOps (h+1) tree) (zg : z.good orderOps h) (free : s.mem 6=top)
    (stack : stacked B R top s.mem (s.mem 19) (tree::parents)) (pack : packPlaced B R top s z) :
    ∃ (cost words : ℕ) (d : NatState),cost≤45 ∧ words≤26 ∧ BEval R (popFrame rev) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+words ∧ packPlaced B R (top+words) d (merged rev (siblings rev tree) z) ∧
      stacked B R (top+words) d.mem (d.mem 19) parents ∧ (merged rev (siblings rev tree) z).good orderOps (h+1) ∧
      fragWeight (merged rev (siblings rev tree) z)=(siblings rev tree).weight+fragWeight z ∧
      ∀j,j∉popRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  obtain ⟨lo,hi,root,rest⟩ := stack
  let p := s.mem (s.mem 19+1)
  let q := s.mem (s.mem 19)
  let u := s.put 22 p
  let v := u.put 19 q
  have pfit := (before _ root).2
  have qfit := stackBound parents rest
  have uf (j : ℕ) (h : j≠22) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne h]
  have keep (j : ℕ) (h : j≠19) (hj : j≠22) : v.mem j=s.mem j := by simp [v,NatState.put,Function.update_of_ne h,uf j hj]
  have up : u.mem 19=s.mem 19 := uf _ (by decide)
  have uq : u.mem (u.mem 19)=q := by rw [up];exact uf _ (by omega)
  have v22 : v.mem 22=p := by simp [v,u,NatState.put]
  have v19 : v.mem 19=q := by simp [v,NatState.put]
  have heap (j : ℕ) (hj : 128 ≤ j) (_ : j<top) : v.mem j=s.mem j := keep j (by omega) (by omega)
  have first : BEval R (.set 22 (.load (reg 19+1))) s 1 u := .set
    ⟨⟨⟨Or.inl (by decide),by omega⟩,by change 1<R;omega⟩,Or.inr (by change 128 ≤ s.mem 19+1;omega),
      by change s.mem (s.mem 19+1)<R;omega⟩
  have second : BEval R (.set 19 (.load (reg 19))) u 1 v := by
    change BEval _ _ _ _ (u.put 19 q);rw [←uq]
    exact .set ⟨⟨Or.inl (by decide),by omega⟩,Or.inr (by change 128 ≤ u.mem 19;omega),by change u.mem (u.mem 19)<R;change q≤top at qfit;omega⟩
  have root' : placed B R top v.mem (v.mem 22) (encode tree) := by
    rw [v22];exact monotonePlaced _ root le_rfl heap
  have p' := keepPack z pack le_rfl (keep 20 (by decide) (by decide)) (keep 21 (by decide) (by decide)) heap
  obtain ⟨n,w,d,nt,wt,b,di,do',d6,pl,g,len,frame⟩ := branch rev tree z v bf cap height width ok zg ((keep 6 (by decide) (by decide)).trans free) root' p'
  obtain ⟨sm,ar⟩ := degree rev tree ok v (by omega) root'
  have run : BEval R (.ifLt (cell 22 7) 3 (rebuildBranch rev false) (rebuildBranch rev true)) v (1+n) d := by
    cases e : (siblings rev tree).isTwo with
    | false => rw [e] at b ar;exact .yes ⟨sm,by change 3<R;omega⟩ (by rw [ar];change 2<3;decide) b
    | true => rw [e] at b ar;exact .no ⟨sm,by change 3<R;omega⟩ (by rw [ar];change 3≤3;decide) b
  have df (j : ℕ) (hj : 128 ≤ j) (ht : j<top) : d.mem j=s.mem j :=
    (frame j (by simp [mergeRegs];omega) (by omega) (by omega) (Or.inl ht)).trans (heap j hj ht)
  have d19 : d.mem 19=q := (frame 19 (by decide) (by decide) (by decide) (Or.inl (by omega))).trans v19
  refine ⟨_,w,d,by omega,wt,.seq first (.seq second run),di,do',d6,pl,?_,g,len,?_⟩
  · rw [d19];exact monotoneStack _ rest (by omega) df
  · intro j nr range
    simp [popRegs] at nr
    exact (frame j (by simp [mergeRegs];tauto) (by tauto) (by tauto) range).trans (keep j (by tauto) (by tauto))

private theorem static (rev : Bool) : (popFrame rev).room := by
  have guts (ar : Bool) : (gather rev ar).room := by
    cases rev <;> cases ar <;> dsimp [gather,firstSibling,middleSibling,cell,pointer,Cmd.room,Expr.need] <;> repeat' apply And.intro
    all_goals decide
  have body (ar : Bool) : (rebuildBranch rev ar).room :=
    ⟨guts ar,⟨by decide,by decide⟩,NativeJoinRebalance.checked.2 rev ar true,NativeJoinRebalance.checked.2 rev ar false⟩
  exact ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,body false,body true⟩

private theorem popResult : NativeSpinePopSpec := by
  exact ⟨fun rev R B top h tree parents z s => unroll (R:=R) (B:=B) (top:=top) (h:=h) rev tree parents z s,static⟩

private def climb (rev : Bool) (z : Fragment) : List Node → Fragment
  | [] => z | t::ts => climb rev (merged rev (siblings rev t) z) ts
private def canClimb (rev : Bool) (R h : ℕ) (z : Fragment) : List Node → Prop
  | [] => True
  | t::ts => Good orderOps (h+1) t ∧ h<R ∧ (siblings rev t).weight+fragWeight z<R ∧
      canClimb rev R (h+1) (merged rev (siblings rev t) z) ts
private theorem climbAppend (rev : Bool) (ts us : List Node) (z : Fragment) :
    climb rev z (ts++us)=climb rev (climb rev z ts) us := by
  induction ts generalizing z with
  | nil => rfl
  | cons a as ih => exact ih _
private theorem extendReady {rev R} (ts : List Node) (h : ℕ) (z : Fragment) (x : Node) (ok : canClimb rev R h z ts)
    (node : Good orderOps (h+ts.length+1) x) (ht : h+ts.length<R)
    (size : (siblings rev x).weight+fragWeight (climb rev z ts)<R) : canClimb rev R h z (ts++[x]) := by
  induction ts generalizing h z with
  | nil => exact ⟨node,ht,size,trivial⟩
  | cons t ts ih =>
    refine ⟨ok.1,ok.2.1,ok.2.2.1,ih _ _ ok.2.2.2 ?_ ?_ size⟩
    · convert node using 1; simp only [List.length_cons]; omega
    · simp only [List.length_cons] at ht;omega
private theorem weights {h} (rev : Bool) (t : Node) (ok : Good orderOps (h+1) t) :
    (siblings rev t).weight+(deeper rev t).count=t.count := by
  cases ok <;> cases rev <;> simp [siblings,deeper,pair,triple,Tree.count,Sides.weight] <;> omega
private theorem nextGood {h} (rev : Bool) (t : Node) (ok : Good orderOps (h+1) t) : Good orderOps h (deeper rev t) := by
  cases ok <;> cases rev <;> assumption
private theorem logical {h} (rev : Bool) (a : Sides) (z : Fragment) (g : a.good h) (p : z.good orderOps h) :
    (merged rev a z).good orderOps (h+1) ∧ fragWeight (merged rev a z)=a.weight+fragWeight z := by
  cases a <;> cases z <;> cases rev <;> simp only [Sides.good,Pack.good] at g p <;>
    constructor
  all_goals first | exact Good.two g p | exact Good.two p g | exact Good.three g p.1 p.2 |
    exact Good.three p.2 p.1 g | exact Good.three g.1 g.2 p | exact Good.three p g.2 g.1 |
    exact ⟨Good.two g.1 g.2,Good.two p.1 p.2⟩ | exact ⟨Good.two g.2 g.1,Good.two p.2 p.1⟩ |
    simp [merged,pairAt,tripleAt,fragWeight,Sides.weight,pair,triple,Tree.count] <;> omega
private theorem recover {h} (rev : Bool) (f : ℕ) (t s : Node) (ok : Good orderOps (h+1) t) :
    merged rev (siblings rev t) (spine orderOps rev f (deeper rev t) s)=spine orderOps rev (f+1) t s := by
  cases ok with
  | @two _ a b ag bg =>
    cases rev with
    | false => cases e : spine orderOps false f b s <;> simp [siblings,deeper,spine,pair,merged,e]
    | true => cases e : spine orderOps true f a s <;> simp [siblings,deeper,spine,pair,merged,e]
  | @three _ a b c ag bg cg =>
    cases rev with
    | false => cases e : spine orderOps false f c s <;> simp [siblings,deeper,spine,triple,merged,e]
    | true => cases e : spine orderOps true f a s <;> simp [siblings,deeper,spine,triple,merged,e]

private theorem path {R h} (rev : Bool) (f : ℕ) (big small : Node) (bg : Good orderOps (h+f) big) (sg : Good orderOps h small)
    (height : h+f<R) (size : big.count+small.count<R) :
    let (x,ps) := spineRoute rev f big
    let z : Fragment := .two x small
    Good orderOps h x ∧ ps.length=f ∧ canClimb rev R h z ps ∧ climb rev z ps=spine orderOps rev f big small ∧
      (spine orderOps rev f big small).good orderOps (h+f) ∧ fragWeight (spine orderOps rev f big small)=big.count+small.count := by
  induction f generalizing big with
  | zero => exact ⟨bg,rfl,trivial,rfl,⟨bg,sg⟩,rfl⟩
  | succ f ih =>
    have w := weights rev big bg
    have dg := nextGood rev big bg
    have recur := ih (deeper rev big) dg (by omega) (by omega)
    generalize e : spineRoute rev f (deeper rev big) = route at recur
    obtain ⟨x,ps⟩ := route
    obtain ⟨xg,plen,rdy,endp,pg,pw⟩ := recur
    have rebuild := recover rev f big small bg
    have ⟨ng,nw⟩ := logical rev (siblings rev big) _ (siblingsGood rev big bg) pg
    simp only [spineRoute,e]
    refine ⟨xg,by simp [plen],extendReady ps h _ big rdy (by simpa [plen,Nat.add_assoc] using bg) (by omega) (by rw [endp];omega),?_,?_,?_⟩
    · rw [climbAppend,endp];exact rebuild
    · rw [←rebuild];exact ng
    · rw [←rebuild,nw,pw];omega

private theorem upLoop {R B rev} (ps : List Node) (top h : ℕ) (z : Fragment) (s : NatState) (bf : B<R)
    (cap : top+26*ps.length<R) (free : s.mem 6=top) (rdy : canClimb rev R h z ps) (good : z.good orderOps h)
    (st : stacked B R top s.mem (s.mem 19) ps) (p : packPlaced B R top s z) :
    ∃ (cost words : ℕ) (d : NatState),cost≤46*ps.length+1 ∧ words≤26*ps.length ∧ BEval R (ascend rev) s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ packPlaced B R (top+words) d (climb rev z ps) ∧
      ∀j,j∉popRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  induction ps generalizing top h z s with
  | nil =>
    change s.mem 19=0 at st
    exact ⟨1,0,s,by decide,by decide,.stop ⟨by change 0<R;omega,⟨Or.inl (by decide),by omega⟩⟩
      (by change s.mem 19≤0;omega),rfl,rfl,free,p,fun _ _ _ => rfl⟩
  | cons t ts ih =>
    have hb := st.1
    have hl := stackBound (t::ts) st
    simp only [List.length_cons] at cap ⊢
    obtain ⟨n,w,u,nt,wt,one,ui,uo,u6,up,us,ug,_,uf⟩ := popResult.1 rev R B top h t ts z s bf (by omega) rdy.2.1
      rdy.2.2.1 rdy.1 good free st p
    obtain ⟨m,v,d,mt,vt,tail,di,do',d6,dp,df⟩ := ih (top+w) (h+1) _ u (by omega) u6 rdy.2.2.2 ug us up
    refine ⟨_,w+v,d,by omega,by omega,.more ⟨by change 0<R;omega,⟨Or.inl (by decide),by omega⟩⟩
      (by change 0<s.mem 19;omega) one tail,di.trans ui,do'.trans uo,by simpa [Nat.add_assoc] using d6,?_,?_⟩
    · simpa [climb,Nat.add_assoc] using dp
    · intro j nr range
      exact (df _ nr (by omega)).trans (uf _ nr (by omega))

private theorem spineProgram : NativeBalancedSpineJoinSpec := by
  refine ⟨?_,fun rev => ⟨NativeJoinDescent.checked.2 rev,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    ⟨by decide,by decide⟩,popResult.2 rev⟩⟩
  intro rev R B top h f big small s bf cap height size bg sg free ctr zero largeR smallR
  have low := before _ smallR
  have pure := path rev f big small bg sg height size
  obtain ⟨n,u,nt,down,ui,uo,u6,_,focus,stack,keep⟩ := NativeJoinDescent.checked.1 rev R B top f (h+f) big [] s bg
    (by omega) (by omega) free ctr largeR zero
  generalize e : spineRoute rev f big = route at pure focus stack
  obtain ⟨x,ps⟩ := route
  obtain ⟨xg,plen,rdy,endp,goalGood,goalSize⟩ := pure
  simp only [List.append_nil] at stack
  let now := top+2*f
  have smallU : placed B R now u.mem (u.mem 16) (encode small) := by
    rw [keep 16 (by decide) (Or.inl (by omega))]
    exact monotonePlaced _ smallR (by dsimp [now];omega)
      (fun j hj ht => keep j (by simp [descentRegisters];omega) (Or.inl ht))
  let t := u.put 20 (u.mem 15)
  let v := t.put 21 (u.mem 16)
  have t16 : t.mem 16=u.mem 16 := by simp [t,NatState.put]
  have frame (j : ℕ) (n20 : j≠20) (n21 : j≠21) : v.mem j=u.mem j := by simp [v,t,NatState.put,Function.update_of_ne,n20,n21]
  have heap (j : ℕ) (hj : 128 ≤ j) (_ : j<now) : v.mem j=u.mem j := frame j (by omega) (by omega)
  have one : BEval R (.set 20 (reg 15)) u 1 t := .set ⟨Or.inl (by decide),by have b := (before _ focus).2;omega⟩
  have two : BEval R (.set 21 (reg 16)) t 1 v := by
    change BEval _ _ _ _ (t.put 21 (u.mem 16));rw [←t16]
    exact .set ⟨Or.inl (by decide),by have b := (before _ smallU).2;dsimp [now] at b;omega⟩
  have p : packPlaced B R now v (.two x small) := by
    constructor
    · rw [show v.mem 20=u.mem 15 by simp [v,t,NatState.put]];exact monotonePlaced _ focus le_rfl heap
    · rw [show v.mem 21=u.mem 16 by simp [v,NatState.put]];exact monotonePlaced _ smallU le_rfl heap
  have ch : stacked B R now v.mem (v.mem 19) ps := by rw [frame 19 (by decide) (by decide)];exact monotoneStack _ stack le_rfl heap
  obtain ⟨m,w,d,mt,wt,up,di,do',d6,pl,df⟩ := upLoop ps now h (.two x small) v bf
    (by dsimp [now];omega) ((frame 6 (by decide) (by decide)).trans u6) rdy ⟨xg,sg⟩ ch p
  have total : now+w=top+(2*f+w) := by dsimp [now];omega
  refine ⟨_,2*f+w,d,by omega,by omega,.seq down (.seq one (.seq two up)),di.trans ui,do'.trans uo,d6.trans total,?_,goalGood,goalSize,?_⟩
  · rwa [total,endp] at pl
  · intro j nr range
    simp [spineWorkRegs] at nr
    exact (df _ (by simp [popRegs];tauto) (by dsimp [now];omega)).trans ((frame j (by tauto) (by tauto)).trans
      (keep j (by simp [descentRegisters];tauto) (by omega)))

private theorem actualHeight {h x} (ok : Good orderOps h x) : x.height=h := by
  induction ok with
  | leaf => rfl
  | two _ _ ih _ => exact congrArg Nat.succ ih
  | three _ _ _ ih _ _ => exact congrArg Nat.succ ih
private theorem finalLink {h R B top} (l r : ℕ) (l0 : 11≤l) (l1 : l<64) (r0 : 11≤r) (r1 : r<64)
    (x y : Node) (s : NatState) (bf : B<R) (cap : top+13<R) (height : h<R) (width : x.count+y.count<R)
    (gx : Good orderOps h x) (gy : Good orderOps h y) (free : s.mem 6=top)
    (pl : placed B R top s.mem (s.mem l) (encode x)) (pr : placed B R top s.mem (s.mem r) (encode y)) :
    ∃ d : NatState,BEval R (.seq (combineCall l r 2) (.set 20 (reg 14))) s 19 d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+13 ∧ placed B R (top+13) d.mem (d.mem 20) (encode (pair orderOps x y)) ∧
      ∀j,j∉mergeRegs → (j<top ∨ top+13≤j) → d.mem j=s.mem j := by
  obtain ⟨hx,_,cx⟩ := NativeJoinNodes.checked.2.1 h x gx
  obtain ⟨_,_,cy⟩ := NativeJoinNodes.checked.2.1 h y gy
  obtain ⟨u,b⟩ := NativeJoinNodes.checked.2.2.1 B R top l r 2 s (encode x) (encode y) l0 l1 r0 r1 bf
    (by omega) cap (by omega) (by omega) free pl pr
  let d := u.put 20 (u.mem 14)
  have keep (j : ℕ) (hj : j≠20) : d.mem j=u.mem j := by simp [d,NatState.put,Function.update_of_ne hj]
  have out : u.mem 14=top := by simpa using b.root
  have move : BEval R (.set 20 (reg 14)) u 1 d := .set ⟨Or.inl (by decide),by omega⟩
  refine ⟨d,.seq b.trace move,b.input,b.output,(keep 6 (by decide)).trans (by simpa using b.cursor),?_,?_⟩
  · rw [show d.mem 20=u.mem 14 by simp [d,NatState.put]]
    exact monotonePlaced _ b.layout le_rfl (fun j hj _ => keep j (by omega))
  · intro j nr range
    simp [mergeRegs] at nr
    exact (keep j (by tauto)).trans (b.frame _ (by simp [joinRegisters];tauto) range)
private theorem finishProgram {R B top h} (rev : Bool) (z : Fragment) (s : NatState) (bf : B<R)
    (cap : top+13<R) (height : h<R) (width : fragWeight z<R) (good : z.good orderOps h) (free : s.mem 6=top)
    (pack : packPlaced B R top s z) :
    ∃ (cost words : ℕ) (d : NatState),cost≤20 ∧ words≤13 ∧ BEval R (finishRoot rev) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+words ∧ placed B R (top+words) d.mem (d.mem 20) (encode (finish orderOps rev z)) ∧
      Good orderOps (finish orderOps rev z).height (finish orderOps rev z) ∧
      ∀j,j∉mergeRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  obtain ⟨sm,flag⟩ := readFlag z pack (by omega)
  cases z with
  | one x =>
    change Good orderOps h x at good
    exact ⟨1,0,s,by decide,by decide,.no ⟨by change 0<R;omega,sm⟩ (by have z:=pack.2;change s.mem 21=0 at z;change s.mem 21≤0;omega)
      (.skip _),rfl,rfl,free,pack.1,(actualHeight good).symm ▸ good,fun _ _ _ => rfl⟩
  | two x y =>
    have pos := flag.mpr (by rfl)
    change x.count+y.count<R at width
    cases rev with
    | false =>
      obtain ⟨d,call,di,do',d6,pl,frame⟩ := finalLink 20 21 (by decide) (by decide) (by decide) (by decide) x y s bf cap height width good.1 good.2 free pack.1 pack.2
      have g := Good.two good.1 good.2
      have code : BEval R (finishRoot false) s 20 d := Executes.yes (a:= (0 : Expr)) (b:=reg 21) (s:=s) ⟨by change 0<R;omega,sm⟩ pos call
      exact ⟨20,13,d,by decide,by decide,code,di,do',d6,pl,(actualHeight g).symm ▸ g,frame⟩
    | true =>
      obtain ⟨d,call,di,do',d6,pl,frame⟩ := finalLink 21 20 (by decide) (by decide) (by decide) (by decide) y x s bf cap height (by omega) good.2 good.1 free pack.2 pack.1
      have g := Good.two good.2 good.1
      have code : BEval R (finishRoot true) s 20 d := Executes.yes (a:= (0 : Expr)) (b:=reg 21) (s:=s) ⟨by change 0<R;omega,sm⟩ pos call
      exact ⟨20,13,d,by decide,by decide,code,di,do',d6,pl,(actualHeight g).symm ▸ g,frame⟩

private theorem cachedHeight {B R top r} (s : NatState) (x : Bin) (r0 : r<64) (cap : top<R) (fit : x.height<R)
    (root : placed B R top s.mem (s.mem r) x) : (cell r 11).small R s.mem ∧ (cell r 11).eval s.mem=x.height := by
  have bound := before _ root
  have at11 : s.mem (s.mem r+11)=x.height := by cases x <;> exact root.2.2.1 11
  exact ⟨⟨⟨⟨Or.inl r0,by omega⟩,by change 11<R;omega⟩,Or.inr (by change 128 ≤ s.mem r+11;omega),
    by change s.mem (s.mem r+11)<R;omega⟩,at11⟩

private theorem selected {R B top} (rev : Bool) (l r : ℕ) (_l0 : 30≤l) (l1 : l<64) (r0 : 30≤r) (r1 : r<64)
    (big small : Node) (s : NatState) (le : small.height≤big.height) (bf : B<R)
    (cap : top+28*(big.height-small.height)+13<R) (height : big.height<R) (width : big.count+small.count<R)
    (bg : Good orderOps big.height big) (sg : Good orderOps small.height small) (free : s.mem 6=top)
    (ll : placed B R top s.mem (s.mem l) (encode big)) (rr : placed B R top s.mem (s.mem r) (encode small)) :
    let f := big.height-small.height
    let answer := finish orderOps rev (spine orderOps rev f big small)
    ∃ (cost words : ℕ) (d : NatState),cost≤54*f+28 ∧ words≤28*f+13 ∧ BEval R (joinCase rev l r) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+words ∧ placed B R (top+words) d.mem (d.mem 20) (encode answer) ∧ Good orderOps answer.height answer ∧
      ∀j,j∉joinWorkRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  let f := big.height-small.height
  have hf : small.height+f=big.height := by dsimp [f];omega
  let a := s.put 15 (s.mem l)
  let b := a.put 16 (s.mem r)
  let c := b.put 17 f
  let d := c.put 19 0
  have aget : a.mem r=s.mem r := by simp [a,NatState.put,Function.update_of_ne (by omega : r≠15)]
  have ab (j : ℕ) (h15 : j≠15) (h16 : j≠16) : b.mem j=s.mem j := by simp [b,a,NatState.put,Function.update_of_ne,h15,h16]
  have cd (j : ℕ) (h17 : j≠17) (h19 : j≠19) : d.mem j=b.mem j := by simp [d,c,NatState.put,Function.update_of_ne,h17,h19]
  have b15 : b.mem 15=s.mem l := by simp [b,a,NatState.put]
  have b16 : b.mem 16=s.mem r := by simp [b,NatState.put]
  have old (j : ℕ) (hj : 128 ≤ j) (_ : j<top) : b.mem j=s.mem j := ab j (by omega) (by omega)
  have heap (j : ℕ) (hj : 128 ≤ j) (_ : j<top) : d.mem j=b.mem j := cd j (by omega) (by omega)
  have bl : placed B R top b.mem (b.mem 15) (encode big) := by rw [b15];exact monotonePlaced _ ll le_rfl old
  have br : placed B R top b.mem (b.mem 16) (encode small) := by rw [b16];exact monotonePlaced _ rr le_rfl old
  have dl : placed B R top d.mem (d.mem 15) (encode big) := by rw [cd 15 (by decide) (by decide)];exact monotonePlaced _ bl le_rfl heap
  have dr : placed B R top d.mem (d.mem 16) (encode small) := by rw [cd 16 (by decide) (by decide)];exact monotonePlaced _ br le_rfl heap
  have bh := (NativeJoinNodes.checked.2.1 _ _ bg).1
  have sh := (NativeJoinNodes.checked.2.1 _ _ sg).1
  obtain ⟨s15,v15⟩ := cachedHeight b (encode big) (by decide) (by omega) (by omega) bl
  obtain ⟨s16,v16⟩ := cachedHeight b (encode small) (by decide) (by omega) (by omega) br
  have one : BEval R (.set 15 (reg l)) s 1 a := .set ⟨Or.inl l1,by have b := (before _ ll).2;omega⟩
  have two : BEval R (.set 16 (reg r)) a 1 b := by
    change BEval _ _ _ _ (a.put 16 (s.mem r));rw [←aget];exact .set ⟨Or.inl r1,by have b := (before _ rr).2;omega⟩
  have three : BEval R (.set 17 (cell 15 11-cell 16 11)) b 1 c := by
    change BEval _ _ _ _ (b.put 17 f)
    have val : (cell 15 11-cell 16 11).eval b.mem=f := by change (cell 15 11).eval b.mem-(cell 16 11).eval b.mem=f;rw [v15,v16,bh,sh]
    rw [←val];exact .set ⟨s15,s16⟩
  have four : BEval R (.set 19 0) c 1 d := .set (by change 0<R;omega)
  have d6 := (cd 6 (by decide) (by decide)).trans ((ab 6 (by decide) (by decide)).trans free)
  have p := spineProgram.1 rev R B top small.height f big small d bf (by dsimp [f];omega) (by omega) width (hf ▸ bg) sg d6
    (by simp [d,c,NatState.put]) (by simp [d,NatState.put]) dl dr
  obtain ⟨n,w,u,nt,wt,spineRun,ui,uo,u6,pack,g,size⟩ := p
  obtain ⟨weight,uf⟩ := size
  obtain ⟨m,v,e,mt,vt,fin,ei,eo,e6,root,good,ef⟩ := finishProgram rev _ u bf (by dsimp [f] at wt;omega) (by omega) (by omega) g u6 pack
  refine ⟨_,w+v,e,by dsimp [f] at nt;omega,by dsimp [f] at wt;omega,.seq one (.seq two (.seq three (.seq four (.seq spineRun fin)))),
    ei.trans ui,eo.trans uo,by simpa [Nat.add_assoc] using e6,by simpa [Nat.add_assoc] using root,good,?_⟩
  intro j nr range
  simp [joinWorkRegs] at nr
  exact (ef j (by simp [mergeRegs];tauto) (by omega)).trans ((uf j (by simp [spineWorkRegs];tauto) (by omega)).trans
    ((cd j (by tauto) (by tauto)).trans (ab j (by tauto) (by tauto))))

private theorem joinRoom : nativeJoin.room := by
  have finishRoom (rev : Bool) : (finishRoot rev).room := by
    cases rev <;> dsimp [finishRoot,combineCall,parentCmd,parentFields,emitFields,cell,pointer,Cmd.room,Expr.need] <;> repeat' apply And.intro
    all_goals decide
  have endpoint (rev : Bool) (x y : ℕ) : (joinCase rev x y).room := by
    exact ⟨⟨by decide,by change 64+1≤128;decide⟩,⟨by decide,by change 64+1≤128;decide⟩,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,spineProgram.2 rev,finishRoom rev⟩
  exact ⟨⟨by decide,by decide⟩,endpoint true 31 30,endpoint false 30 31⟩

private theorem ownedJoin : NativePersistentJoinSpec := by
  refine ⟨?_,joinRoom⟩
  intro R B top a b s bf cap height width ag bg free ap bp
  have ah := (NativeJoinNodes.checked.2.1 _ _ ag).1
  have bh := (NativeJoinNodes.checked.2.1 _ _ bg).1
  obtain ⟨asm,av⟩ := cachedHeight s (encode a) (by decide) (by omega) (by omega) ap
  obtain ⟨bsm,bv⟩ := cachedHeight s (encode b) (by decide) (by omega) (by omega) bp
  by_cases le : b.height≤a.height
  · have eq : heightDistance a b=a.height-b.height := by unfold heightDistance;omega
    rw [eq] at cap ⊢
    obtain ⟨n,w,d,nt,wt,one,di,do',d6,pl,good,frame⟩ := selected false 30 31 (by decide) (by decide) (by decide) (by decide)
      a b s le bf cap (by omega) width ag bg free ap bp
    refine ⟨_,w,d,by omega,wt,.no ⟨asm,bsm⟩ (by rw [av,bv,ah,bh];omega) one,di,do',d6,?_,?_,frame⟩
    · simpa [join,le] using pl
    · simpa [join,le] using good
  · have eq : heightDistance a b=b.height-a.height := by unfold heightDistance;omega
    rw [eq] at cap ⊢
    obtain ⟨n,w,d,nt,wt,one,di,do',d6,pl,good,frame⟩ := selected true 31 30 (by decide) (by decide) (by decide) (by decide)
      b a s (by omega) bf cap (by omega) (by omega) bg ag free bp ap
    refine ⟨_,w,d,by omega,wt,.yes ⟨asm,bsm⟩ (by rw [av,bv,ah,bh];omega) one,di,do',d6,?_,?_,frame⟩
    · simpa [join,le] using pl
    · simpa [join,le] using good
namespace OwnedRank

open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM


private theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    refine ⟨row.old,row.lower.trans later,?_⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · refine ⟨row.old,row.lower.trans later,?_⟩
      intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
private theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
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


private def Reads (B R top : ℕ) (s : NatState) (e : Expr) (x : Bin) : Prop := e.small R s.mem ∧ placed B R top s.mem (e.eval s.mem) x
private def Val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.small R s.mem ∧ e.eval s.mem=x
private theorem forkInfo {B R top ar l r} (s : NatState) (cap : top<R) (cf : l.raw.entries.length<R) (af : ar<R)
    (root : placed B R top s.mem (s.mem 38) (.fork ar l r)) :
    Reads B R top s (cell 38 5) l ∧ Reads B R top s (cell 38 6) r ∧ Val R s (cell 38 1) l.raw.entries.length ∧ Val R s (cell 38 7) ar := by
  obtain ⟨hb,he,fields,pl,pr⟩ := root
  have lb := (before _ pl).2;have rb := (before _ pr).2
  have c1 : s.mem (s.mem 38+1)=l.raw.entries.length := fields 1
  have c7 : s.mem (s.mem 38+7)=ar := fields 7
  have check (j : ℕ) (js : j<R) (val : s.mem (s.mem 38+j)<R) : (cell 38 j).small R s.mem :=
    ⟨⟨⟨Or.inl (by decide),by omega⟩,js⟩,Or.inr (by change 128 ≤ s.mem 38+j;omega),val⟩
  exact ⟨⟨check 5 (by omega) (by omega),pl⟩,⟨check 6 (by omega) (by omega),pr⟩,
    ⟨check 1 (by omega) (by omega),c1⟩,⟨check 7 (by omega) (by omega),c7⟩⟩
private theorem midInfo {B R top a b c} (s : NatState) (cap : top<R) (af : a.raw.entries.length<R) (bf : b.raw.entries.length<R)
    (root : placed B R top s.mem (s.mem 38) (.fork 3 a (.fork 2 b c))) :
    Reads B R top s (innerCell 38 5) b ∧ Reads B R top s (innerCell 38 6) c ∧ Val R s (innerCell 38 1) b.raw.entries.length := by
  have start := before _ root
  obtain ⟨sm,hb,he,fields,pl,pr⟩ := (forkInfo s cap af (by omega) root).2.1
  have lb := (before _ pl).2;have rb := (before _ pr).2
  have c1 : s.mem ((cell 38 6).eval s.mem+1)=b.raw.entries.length := fields 1
  have check (j : ℕ) (js : j<R) (val : s.mem ((cell 38 6).eval s.mem+j)<R) : (innerCell 38 j).small R s.mem :=
    ⟨⟨sm,js⟩,Or.inr (by change 128 ≤ (cell 38 6).eval s.mem+j;omega),val⟩
  exact ⟨⟨check 5 (by omega) (by omega),pl⟩,⟨check 6 (by omega) (by omega),pr⟩,⟨check 1 (by omega) (by omega),c1⟩⟩
private theorem bind {B R top} (s : NatState) (e : Expr) (index : ℕ) (x : Bin) (r : Reads B R top s e x) (ix : index<R) :
    ∃ d : NatState,BEval R (bindRankChoice e index) s 2 d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 35=s.mem 35 ∧ d.mem 37=index ∧ placed B R top d.mem (d.mem 36) x ∧ ∀j,j≠36 → j≠37 → d.mem j=s.mem j := by
  let u := s.put 36 (e.eval s.mem)
  let d := u.put 37 index
  have keep (j : ℕ) (h36 : j≠36) (h37 : j≠37) : d.mem j=s.mem j := by simp [d,u,NatState.put,Function.update_of_ne,h36,h37]
  refine ⟨d,.seq (.set r.1) (.set ix),rfl,rfl,keep 35 (by decide) (by decide),by simp [d,NatState.put],?_,keep⟩
  rw [show d.mem 36=e.eval s.mem by simp [d,u,NatState.put]];exact monotonePlaced _ r.2 le_rfl (fun j hj _ => keep j (by omega) (by omega))
private theorem reduceRank {R B top : ℕ} (s : NatState) (n k : ℕ) (x : Bin) (e : Expr)
    (v : Val R s e k) (reg : s.mem 35=n) (nf : n<R) (root : placed B R top s.mem (s.mem 38) x) :
    ∃d : NatState,BEval R (.set 35 (Expr.reg 35-e)) s 1 d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 35=n-k ∧ placed B R top d.mem (d.mem 38) x ∧ ∀j,j≠35 → d.mem j=s.mem j := by
  let d := s.put 35 (n-k)
  have keep (j : ℕ) (hj : j≠35) : d.mem j=s.mem j := by simp [d,NatState.put,Function.update_of_ne hj]
  have val : (Expr.reg 35-e).eval s.mem=n-k := by change s.mem 35-e.eval s.mem=n-k;rw [reg,v.2]
  have act : BEval R (.set 35 (Expr.reg 35-e)) s 1 d := by
    change BEval _ _ _ _ (s.put 35 (n-k));rw [←val];exact .set ⟨⟨Or.inl (by decide),by omega⟩,v.1⟩
  refine ⟨d,act,rfl,rfl,by simp [d,NatState.put],?_,keep⟩
  rw [keep 38 (by decide)];exact monotonePlaced _ root le_rfl (fun j hj _ => keep j (by omega))

private structure Chosen (B R top : ℕ) (s d : NatState) (p : RankPick) : Prop where
  input : d.input=s.input
  output : d.output=s.output
  rank : d.mem 35=p.rank
  slot : d.mem 37=p.slot
  child : placed B R top d.mem (d.mem 36) (encode p.tree)
  frame : ∀j,j≠35 → j≠36 → j≠37 → d.mem j=s.mem j
private def Choice (B R top limit : ℕ) (cmd : Cmd) (s : NatState) (p : RankPick) :=
  ∃ (cost : ℕ) (d : NatState),cost≤limit ∧ BEval R cmd s cost d ∧ Chosen B R top s d p
private theorem bindChoice {B R top} (s : NatState) (e : Expr) (k n : ℕ) (x : Node) (nf : s.mem 35=n)
    (r : Reads B R top s e (encode x)) (ix : k<R) : Choice B R top 2 (bindRankChoice e k) s ⟨x,n,k⟩ := by
  obtain ⟨d,a,i,o,rank,slot,child,frame⟩ := bind s e k _ r ix
  exact ⟨2,d,by decide,a,⟨i,o,rank.trans nf,slot,child,fun j _ => frame j⟩⟩
private theorem yesChoice {B R top limit a b x y s p} (sm : a.small R s.mem ∧ b.small R s.mem)
    (test : a.eval s.mem<b.eval s.mem) (branch : Choice B R top limit x s p) :
    Choice B R top (1+limit) (.ifLt a b x y) s p := by
  obtain ⟨c,d,t,run,out⟩ := branch;exact ⟨_,d,by omega,.yes sm test run,out⟩
private theorem noChoice {B R top limit a b x y s p} (sm : a.small R s.mem ∧ b.small R s.mem)
    (test : b.eval s.mem≤a.eval s.mem) (branch : Choice B R top limit y s p) :
    Choice B R top (1+limit) (.ifLt a b x y) s p := by
  obtain ⟨c,d,t,run,out⟩ := branch;exact ⟨_,d,by omega,.no sm test run,out⟩
private theorem prefixChoice {B R top limit cmd a s u p} (step : BEval R a s 1 u) (ui : u.input=s.input)
    (uo : u.output=s.output) (uf : ∀j,j≠35 → u.mem j=s.mem j) (branch : Choice B R top limit cmd u p) :
    Choice B R top (1+limit) (.seq a cmd) s p := by
  obtain ⟨n,d,nt,run,z⟩ := branch
  exact ⟨_,d,by omega,.seq step run,⟨z.input.trans ui,z.output.trans uo,z.rank,z.slot,z.child,
    fun j n35 n36 n37 => (z.frame j n35 n36 n37).trans (uf j n35)⟩⟩
private theorem widen {B R top m n cmd s p} (g : Choice B R top m cmd s p) (le : m≤n) : Choice B R top n cmd s p := by
  obtain ⟨c,d,t,run,p⟩ := g;exact ⟨c,d,by omega,run,p⟩
private theorem remainingThree {B R top} (s : NatState) (a b c : Node) (n : ℕ) (atR : s.mem 35=n) (cap : top<R) (nf : n<R)
    (af : (encode a).raw.entries.length<R) (bf : (encode b).raw.entries.length=b.count) (cf : b.count<R)
    (root : placed B R top s.mem (s.mem 38) (.fork 3 (encode a) (.fork 2 (encode b) (encode c)))) :
    Choice B R top 4 middleOrLast s (if n≤b.count then ⟨b,n,1⟩ else ⟨c,n-b.count,2⟩) := by
  obtain ⟨middle,last,val⟩ := midInfo s cap af (by omega) root
  have atB : Val R s (innerCell 38 1) b.count := bf ▸ val
  have reg : (Expr.reg 35).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  have big := before _ root
  by_cases inside : n≤b.count
  · rw [if_pos inside]
    exact widen (noChoice (a:=innerCell 38 1) (b:=Expr.reg 35) ⟨atB.1,reg⟩ (by change s.mem 35≤_;rw [atB.2];omega)
      (bindChoice s _ 1 n b atR middle (by omega))) (by decide)
  · rw [if_neg inside]
    obtain ⟨u,sub,ui,uo,u35,rt,uf⟩ := reduceRank s n b.count _ _ atB atR nf root
    have read := (midInfo u cap af (by omega) rt).2.1
    exact yesChoice (a:=innerCell 38 1) (b:=Expr.reg 35) ⟨atB.1,reg⟩ (by change _<s.mem 35;rw [atB.2];omega)
      (prefixChoice sub ui uo uf (bindChoice u _ 2 (n-b.count) c u35 read (by omega)))

private theorem chooseRun {B R top h} (s : NatState) (t : Node) (n : ℕ) (g : Good orderOps (h+1) t)
    (atR : s.mem 35=n) (cap : top<R) (width : t.count<R) (nf : n<R) (root : placed B R top s.mem (s.mem 38) (encode t)) :
    Choice B R top 7 chooseRankChild s (rankChild n t) := by
  have big := before _ root
  have reg : (Expr.reg 35).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  cases g with
  | @two _ a b ag bg =>
    change a.count+b.count<R at width
    have ac := (labels ag).2.2
    have root' : placed B R top s.mem (s.mem 38) (.fork 2 (encode a) (encode b)) := root
    obtain ⟨l,r,cnt,deg⟩ := forkInfo s cap (by omega) (by omega) root'
    have val : Val R s (cell 38 1) a.count := ac ▸ cnt
    by_cases inside : n≤a.count
    · simp only [pair,rankChild,if_pos inside]
      exact widen (noChoice (a:=cell 38 1) (b:=Expr.reg 35) ⟨val.1,reg⟩ (by change s.mem 35≤_;rw [val.2];omega)
        (bindChoice s _ 0 n a atR l (by omega))) (by decide)
    · simp only [pair,rankChild,if_neg inside]
      obtain ⟨u,sub,ui,uo,u35,rt,uf⟩ := reduceRank s n a.count _ _ val atR nf root'
      obtain ⟨_,r,_,deg⟩ := forkInfo u cap (by omega) (by omega) rt
      have right : Choice B R top 3 pastFirstChild u ⟨b,n-a.count,2⟩ :=
        yesChoice (a:=cell 38 7) (b:=3) ⟨deg.1,by change 3<R;omega⟩ (by rw [deg.2];change 2<3;decide)
          (bindChoice u _ 2 _ b u35 r (by omega))
      exact widen (yesChoice (a:=cell 38 1) (b:=Expr.reg 35) ⟨val.1,reg⟩ (by change _<s.mem 35;rw [val.2];omega)
        (prefixChoice sub ui uo uf right)) (by decide)
  | @three _ a b c ag bg cg =>
    change a.count+b.count+c.count<R at width
    have ac := (labels ag).2.2
    have bc := (labels bg).2.2
    have root' : placed B R top s.mem (s.mem 38) (.fork 3 (encode a) (.fork 2 (encode b) (encode c))) := root
    obtain ⟨l,r,cnt,deg⟩ := forkInfo s cap (by omega) (by omega) root'
    have val : Val R s (cell 38 1) a.count := ac ▸ cnt
    by_cases inside : n≤a.count
    · simp only [triple,rankChild,if_pos inside]
      exact widen (noChoice (a:=cell 38 1) (b:=Expr.reg 35) ⟨val.1,reg⟩ (by change s.mem 35≤_;rw [val.2];omega)
        (bindChoice s _ 0 n a atR l (by omega))) (by decide)
    · simp only [triple,rankChild,if_neg inside]
      obtain ⟨u,sub,ui,uo,u35,rt,uf⟩ := reduceRank s n a.count _ _ val atR nf root'
      obtain ⟨_,_,_,deg⟩ := forkInfo u cap (by omega) (by omega) rt
      have right : Choice B R top 5 pastFirstChild u (if n-a.count≤b.count then ⟨b,n-a.count,1⟩ else ⟨c,n-a.count-b.count,2⟩) :=
        noChoice (a:=cell 38 7) (b:=3) ⟨deg.1,by change 3<R;omega⟩ (by rw [deg.2];change 3≤3;decide)
          (remainingThree u a b c _ u35 cap (by omega) (by omega) bc (by omega) rt)
      exact yesChoice (a:=cell 38 1) (b:=Expr.reg 35) ⟨val.1,reg⟩ (by change _<s.mem 35;rw [val.2];omega)
        (prefixChoice sub ui uo uf right)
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

private theorem stackMove {B R top later m m' p} (xs : List (Node×ℕ)) (ok : rankStack B R top m p xs)
    (le : top≤later) (same : ∀j,128 ≤ j → j<top → m' j=m j) : rankStack B R later m' p xs := by
  induction xs generalizing p with
  | nil => exact ok
  | cons a ts ih =>
    obtain ⟨tree,slot⟩ := a
    obtain ⟨hb,he,tag,h,s⟩ := ok
    refine ⟨hb,by omega,(same _ (by omega) (by omega)).trans tag,?_,?_⟩
    · rw [same (p+1) (by omega) (by omega)];exact monotonePlaced _ h le same
    · rw [same p hb (by omega)];exact ih s
private theorem stackFits {B R top m p} (xs : List (Node×ℕ)) (ok : rankStack B R top m p xs) : p≤top := by
  cases xs with | nil => change p=0 at ok;omega | cons a es => exact (Nat.le_add_right p 3).trans ok.2.1

private theorem push {R B top} (s : NatState) (x y : Node) (ps : List (Node×ℕ)) (slot : ℕ) (cap : top+3<R)
    (free : s.mem 6=top) (slotEq : s.mem 37=slot) (slotFit : slot<R) (old : placed B R top s.mem (s.mem 38) (encode x))
    (child : placed B R top s.mem (s.mem 36) (encode y)) (stack : rankStack B R top s.mem (s.mem 34) ps) :
    ∃ d : NatState,BEval R pushRankFrame s 6 d ∧ d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+3 ∧
      placed B R (top+3) d.mem (d.mem 38) (encode y) ∧ rankStack B R (top+3) d.mem (d.mem 34) ((x,slot)::ps) ∧
      ∀j,j≠6 → j≠34 → j≠38 → (j<top ∨ top+3≤j) → d.mem j=s.mem j := by
  have p := before _ old
  have q := before _ child
  have stk := stackFits ps stack
  have big : 128 ≤ top := by omega
  have valid : ∀e∈rankFrameFields,SafeRead top s.mem e ∧ e.small R s.mem := by
    intro e he;simp [rankFrameFields] at he
    rcases he with rfl|rfl|rfl
    all_goals exact ⟨by change _<top;omega,Or.inl (by decide),by omega⟩
  obtain ⟨u,stores,ui,uo,mem⟩ := emit_run R top 6 0 rankFrameFields s (by decide) free big cap valid
  change ∀i,u.mem i=extend s.mem top [s.mem 34,s.mem 38,s.mem 37] i at mem
  have uf (j : ℕ) (range : j<top ∨ top+3≤j) : u.mem j=s.mem j := by
    rw [mem]
    rcases range with lt|le
    · simp [extend,show ¬ top≤j by omega]
    · have h : [s.mem 34,s.mem 38,s.mem 37].length≤j-top := by change 3≤j-top;omega
      simp [extend,show top≤j by omega,List.getElem?_eq_none h]
  have w0 : u.mem top=s.mem 34 := by simp [mem,extend]
  have w1 : u.mem (top+1)=s.mem 38 := by simp [mem,extend]
  have w2 : u.mem (top+2)=s.mem 37 := by simp [mem,extend]
  let a := u.put 34 top
  let b := a.put 6 (top+3)
  let d := b.put 38 (s.mem 36)
  have tail (j : ℕ) (j6 : j≠6) (j34 : j≠34) (j38 : j≠38) : d.mem j=u.mem j := by
    simp [d,b,a,NatState.put,Function.update_of_ne,j6,j34,j38]
  have keep (j : ℕ) (j6 : j≠6) (j34 : j≠34) (j38 : j≠38) (range : j<top ∨ top+3≤j) : d.mem j=s.mem j := (tail j j6 j34 j38).trans (uf j range)
  have heap (j : ℕ) (hj : 128 ≤ j) (ht : j<top) : d.mem j=s.mem j := keep j (by omega) (by omega) (by omega) (Or.inl ht)
  have u6 := (uf 6 (Or.inl (by omega))).trans free
  have a6 : a.mem 6=top := by simp [a,NatState.put,u6]
  have b36 : b.mem 36=s.mem 36 := by simp [b,a,NatState.put,uf 36 (Or.inl (by omega))]
  have one : BEval R (.set 34 (reg 6)) u 1 a := by change BEval _ _ _ _ (u.put 34 top);rw [←u6];exact .set ⟨Or.inl (by decide),by omega⟩
  have two : BEval R (.set 6 (reg 6+3)) a 1 b := by change BEval _ _ _ _ (a.put 6 (top+3));rw [←a6];exact .set ⟨⟨Or.inl (by decide),by omega⟩,by change 3<R;omega⟩
  have three : BEval R (.set 38 (reg 36)) b 1 d := by change BEval _ _ _ _ (b.put 38 (s.mem 36));rw [←b36];exact .set ⟨Or.inl (by decide),by omega⟩
  refine ⟨d,.seq stores (.seq one (.seq two three)),ui,uo,by simp [d,b,NatState.put],?_,?_,keep⟩
  · rw [show d.mem 38=s.mem 36 by simp [d,NatState.put]];exact monotonePlaced _ child (by omega) heap
  · rw [show d.mem 34=top by simp [d,b,a,NatState.put]]
    refine ⟨big,le_rfl,?_,?_,?_⟩
    · exact (tail _ (by omega) (by omega) (by omega)).trans (w2.trans slotEq)
    · rw [tail _ (by omega) (by omega) (by omega),w1];exact monotonePlaced _ old (by omega) heap
    · rw [tail _ (by omega) (by omega) (by omega),w0];exact stackMove ps stack (by omega) heap

private theorem next {h} (n : ℕ) (t : Node) (ok : Good orderOps (h+1) t) :
    let ch := rankChild n t
    Good orderOps h ch.tree ∧ ch.slot≤2 ∧ ch.rank≤n ∧ ch.tree.count≤t.count := by
  cases ok with
  | @two _ a b ag bg =>
    by_cases q : n≤a.count
    · simp only [pair,rankChild,if_pos q]; exact ⟨ag,by decide,le_rfl,by change a.count≤a.count+b.count;omega⟩
    · simp only [pair,rankChild,if_neg q]; exact ⟨bg,by decide,by omega,by change b.count≤a.count+b.count;omega⟩
  | @three _ a b c ag bg cg =>
    by_cases q : n≤a.count
    · simp only [triple,rankChild,if_pos q]; exact ⟨ag,by decide,le_rfl,by change a.count≤a.count+b.count+c.count;omega⟩
    · by_cases w : n-a.count≤b.count
      · simp only [triple,rankChild,if_neg q,if_pos w]; exact ⟨bg,by decide,by omega,by change b.count≤a.count+b.count+c.count;omega⟩
      · simp only [triple,rankChild,if_neg q,if_neg w]; exact ⟨cg,by decide,by omega,by change c.count≤a.count+b.count+c.count;omega⟩
private theorem tag {B R top h} (s : NatState) (t : Node) (ok : Good orderOps h t) (cap : top<R)
    (root : placed B R top s.mem (s.mem 38) (encode t)) : Val R s (cell 38 0) (if h=0 then 0 else 1) := by
  have p := before _ root
  have k : s.mem (s.mem 38+0)=(if h=0 then 0 else 1) := by
    cases ok with
    | leaf x => obtain ⟨k,n⟩ := x;exact root.2.2.1 0
    | two => exact root.2.2.1 0
    | three => exact root.2.2.1 0
  refine ⟨⟨⟨⟨Or.inl (by decide),by omega⟩,by change 0<R;omega⟩,Or.inr (by change 128 ≤ s.mem 38+0;omega),?_⟩,k⟩
  change s.mem (s.mem 38+0)<R;rw [k];split <;> omega

private theorem loop {R B} (h : ℕ) (top n : ℕ) (t : Node) (ps : List (Node×ℕ)) (s : NatState)
    (cap : top+3*h<R) (cf : t.count<R) (nf : n<R) (good : Good orderOps h t) (free : s.mem 6=top) (nr : s.mem 35=n)
    (root : placed B R top s.mem (s.mem 38) (encode t)) (st : rankStack B R top s.mem (s.mem 34) ps) :
    let route := rankRoute h t n
    ∃ (cost : ℕ) (d : NatState),cost≤14*h+1 ∧ BEval R rankDescent s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+3*h ∧ d.mem 35=route.rank ∧ placed B R (top+3*h) d.mem (d.mem 38) (encode route.focus) ∧
      rankStack B R (top+3*h) d.mem (d.mem 34) (route.parents++ps) ∧
      ∀j,j∉rankRegs → (j<top ∨ top+3*h≤j) → d.mem j=s.mem j := by
  obtain ⟨sm,k⟩ := tag s t good (by omega) root
  induction h generalizing top n t ps s with
  | zero =>
    exact ⟨1,s,by decide,.stop ⟨by change 0<R;omega,sm⟩ (by rw [k];change 0≤0;decide),rfl,rfl,free,nr,root,st,fun _ _ _ => rfl⟩
  | succ h ih =>
    have lim := before _ root
    have big : 128 ≤ top := by omega
    obtain ⟨m,u,mt,choose,ch⟩ := chooseRun s t n good nr (by omega) cf nf root
    have uf (j : ℕ) (j35 : j≠35) (j36 : j≠36) (j37 : j≠37) := ch.frame j j35 j36 j37
    have heap (j : ℕ) (hj : 128 ≤ j) (_ : j<top) : u.mem j=s.mem j := uf j (by omega) (by omega) (by omega)
    have old : placed B R top u.mem (u.mem 38) (encode t) := by rw [uf 38 (by decide) (by decide) (by decide)];exact monotonePlaced _ root le_rfl heap
    have ust : rankStack B R top u.mem (u.mem 34) ps := by rw [uf 34 (by decide) (by decide) (by decide)];exact stackMove _ st le_rfl heap
    obtain ⟨cg,slot,rank,pop⟩ := next n t good
    obtain ⟨v,push,vi,vo,v6,child,stk,frame⟩ := push u t _ ps _ (by omega)
      ((uf 6 (by decide) (by decide) (by decide)).trans free) ch.slot (by omega) old ch.child ust
    have v35 := (frame 35 (by decide) (by decide) (by decide) (Or.inl (by omega))).trans ch.rank
    have cap' : top+3+3*h<R := by omega
    have ts := tag v _ cg (by omega) child
    obtain ⟨c,d,ct,tail,di,do',d6,d35,dp,ds,df⟩ := ih (top+3) _ _ _ v cap' (by omega) (by omega) cg v6 v35 child stk ts.1 ts.2
    have total : top+3+3*h=top+3*(h+1) := by omega
    let route := rankRoute h (rankChild n t).tree (rankChild n t).rank
    refine ⟨_,d,by omega,.more ⟨by change 0<R;omega,sm⟩ (by rw [k];change 0<1;decide) (.seq choose push) tail,di.trans (vi.trans ch.input),
      do'.trans (vo.trans ch.output),d6.trans total,d35,?_,?_,?_⟩
    · simpa [rankRoute,total] using dp
    · simpa [rankRoute,total,List.append_assoc] using ds
    · intro j nr range
      simp [rankRegs] at nr
      exact (df _ (by simp [rankRegs];tauto) (by omega)).trans ((frame _ (by tauto) (by tauto) (by tauto) (by omega)).trans
        (uf j (by tauto) (by tauto) (by tauto)))

theorem checked : NativeRankRoutingSpec := by
  refine ⟨fun R B top n h t ps s => loop (R:=R) (B:=B) h top n t ps s,?_⟩
  dsimp [rankDescent,pushRankFrame,rankFrameFields,emitFields,chooseRankChild,pastFirstChild,middleOrLast,bindRankChoice,innerCell,cell,pointer,Cmd.room,Expr.need]
  decide

end OwnedRank
namespace OwnedSplit

open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM


private theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    refine ⟨row.old,row.lower.trans later,?_⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · refine ⟨row.old,row.lower.trans later,?_⟩
      intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
private theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩

private theorem htCount {h t} (ok : Good orderOps h t) : t.height=h ∧ h<t.count := by
  induction ok with
  | leaf => exact ⟨rfl,by change 0<1;decide⟩
  | @two h a b _ _ ha hb => exact ⟨congrArg Nat.succ ha.1,by change h+1<a.count+b.count;omega⟩
  | @three h a b c _ _ _ ha hb hc => exact ⟨congrArg Nat.succ ha.1,by change h+1<a.count+b.count+c.count;omega⟩
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact monotonePlaced _ p le heap
private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (before _ p).2;omega
private theorem copyRoot {R B top} (s : NatState) (src dst : ℕ) (x : Table) (sh : src<64) (dh : dst<64)
    (cap : top<R) (p : optionPlaced B R top s src x) :
    ∃ d : NatState,BEval R (.set dst (reg src)) s 1 d ∧ d.input=s.input ∧ d.output=s.output ∧ optionPlaced B R top d dst x ∧
      ∀j,j≠dst → d.mem j=s.mem j := by
  let d := s.put dst (s.mem src)
  have keep (j : ℕ) (n : j≠dst) : d.mem j=s.mem j := by simp [d,NatState.put,Function.update_of_ne n]
  exact ⟨d,.set ⟨Or.inl sh,optFits x s src p cap⟩,rfl,rfl,optTransport x s d src dst p le_rfl (by simp [d,NatState.put])
    (fun j hj _ => keep j (by omega)),keep⟩
private theorem rootCat {R B top} (a b : Table) (s : NatState) (bf : B<R) (big : 128 ≤ top)
    (cap : top+41*joinCost a b<R) (width : optCount a+optCount b<R) (ag : Sound orderOps a) (bg : Sound orderOps b)
    (free : s.mem 6=top) (ap : optionPlaced B R top s 30 a) (bp : optionPlaced B R top s 31 b) :
    ∃ (cost words : ℕ) (d : NatState),cost≤56*joinCost a b ∧ words≤41*joinCost a b ∧ BEval R nativeCat s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ optionPlaced B R (top+words) d 20 (cat orderOps a b) ∧
      Sound orderOps (cat orderOps a b) ∧ ∀j,j∉joinWorkRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  have tcap : top<R := by omega
  have s30 : (reg 30).small R s.mem := ⟨Or.inl (by decide),optFits a s 30 ap tcap⟩
  have s31 : (reg 31).small R s.mem := ⟨Or.inl (by decide),optFits b s 31 bp tcap⟩
  have zero : (0 : Expr).small R s.mem := by change 0<R;omega
  cases a with
  | none =>
    change s.mem 30=0 at ap
    obtain ⟨d,c,di,do',pl,frame⟩ := copyRoot s 31 20 b (by decide) (by decide) tcap bp
    refine ⟨2,0,d,by simp [joinCost],by simp,.no ⟨zero,s30⟩ (by change s.mem 30≤0;omega) c,di,do',
      (frame 6 (by decide)).trans free,pl,bg,fun j nr _ => frame j (by simp [joinWorkRegs] at nr;tauto)⟩
  | some x =>
    have px := (before _ ap).1
    cases b with
    | none =>
      change s.mem 31=0 at bp
      obtain ⟨d,c,di,do',pl,frame⟩ := copyRoot s 30 20 (some x) (by decide) (by decide) tcap ap
      refine ⟨3,0,d,by change 3≤56;decide,by simp,.yes ⟨zero,s30⟩ (by change 0<s.mem 30;omega)
        (.no ⟨zero,s31⟩ (by change s.mem 31≤0;omega) c),di,do',(frame 6 (by decide)).trans free,pl,ag,
        fun j nr _ => frame j (by simp [joinWorkRegs] at nr;tauto)⟩
    | some y =>
      have py := (before _ bp).1
      obtain gx := ag x (by simp)
      obtain gy := bg y (by simp)
      have hx := (htCount gx).2
      have hy := (htCount gy).2
      change x.count+y.count<R at width
      change top+41*(1+heightDistance x y)<R at cap
      obtain ⟨n,w,d,nt,wt,act,di,do',d6,pl,g,frame⟩ := ownedJoin.1 R B top x y s bf (by omega) (by omega) width gx gy free ap bp
      refine ⟨_,w,d,?_,?_,.yes ⟨zero,s30⟩ (by change 0<s.mem 30;omega) (.yes ⟨zero,s31⟩ (by change 0<s.mem 31;omega) act),di,do',d6,pl,?_,frame⟩
      · change 1+(1+n)≤56*(1+heightDistance x y);omega
      · change w≤41*(1+heightDistance x y);omega
      · intro t h;change t∈(some (join orderOps x y)) at h;have eq := Option.mem_some_iff.mp h;subst t;exact g

private theorem catRun {R B top} (l r dst : ℕ) (_lr : 38≤l) (lh : l<64) (rr : 38≤r) (rh : r<64) (dr : 38≤dst) (dh : dst<64)
    (a b : Table) (s : NatState) (bf : B<R) (big : 128 ≤ top) (cap : top+41*joinCost a b<R) (width : optCount a+optCount b<R)
    (ag : Sound orderOps a) (bg : Sound orderOps b) (free : s.mem 6=top) (ap : optionPlaced B R top s l a) (bp : optionPlaced B R top s r b) :
    ∃ (cost words : ℕ) (d : NatState),cost≤60*joinCost a b ∧ words≤41*joinCost a b ∧ BEval R (catCall l r dst) s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ optionPlaced B R (top+words) d dst (cat orderOps a b) ∧
      Sound orderOps (cat orderOps a b) ∧ ∀j,j∉callRegisters dst → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  have tcap : top<R := by omega
  obtain ⟨u,first,ui,uo,left,uf⟩ := copyRoot s l 30 a lh (by decide) tcap ap
  have ub := optTransport b s u r r bp le_rfl (uf r (by omega)) (fun j hj _ => uf j (by omega))
  obtain ⟨v,second,vi,vo,right,vf⟩ := copyRoot u r 31 b rh (by decide) tcap ub
  have va := optTransport a u v 30 30 left le_rfl (vf 30 (by decide)) (fun j hj _ => vf j (by omega))
  have v6 := (vf 6 (by decide)).trans ((uf 6 (by decide)).trans free)
  obtain ⟨n,w,t,nt,wt,act,ti,to',t6,root,good,tf⟩ := rootCat a b v bf big cap width ag bg v6 va right
  obtain ⟨d,last,di,do',pl,df⟩ := copyRoot t 20 dst _ (by decide) dh (by omega) root
  have pos : 1≤joinCost a b := by cases a <;> cases b <;> simp [joinCost]
  refine ⟨_,w,d,by omega,wt,.seq first (.seq second (.seq act last)),di.trans (ti.trans (vi.trans ui)),
    do'.trans (to'.trans (vo.trans uo)),(df 6 (by omega)).trans t6,pl,good,?_⟩
  intro j nr range
  simp [callRegisters] at nr
  exact (df _ nr.1).trans ((tf _ nr.2.2.2 range).trans ((vf _ nr.2.2.1).trans (uf _ nr.2.1)))
private theorem weights {h} (rev : Bool) (t : Node) (ok : Good orderOps (h+1) t) :
    (siblings rev t).weight+(deeper rev t).count=t.count := by
  cases ok <;> cases rev <;> simp [siblings,deeper,pair,triple,Tree.count,Sides.weight] <;> omega
private theorem nextGood {h} (rev : Bool) (t : Node) (ok : Good orderOps (h+1) t) : Good orderOps h (deeper rev t) := by
  cases ok <;> cases rev <;> assumption
private theorem recover {h} (rev : Bool) (f : ℕ) (t s : Node) (ok : Good orderOps (h+1) t) :
    merged rev (siblings rev t) (spine orderOps rev f (deeper rev t) s)=spine orderOps rev (f+1) t s := by
  cases ok with
  | @two _ a b ag bg =>
    cases rev with
    | false => cases e : spine orderOps false f b s <;> simp [siblings,deeper,spine,pair,merged,e]
    | true => cases e : spine orderOps true f a s <;> simp [siblings,deeper,spine,pair,merged,e]
  | @three _ a b c ag bg cg =>
    cases rev with
    | false => cases e : spine orderOps false f c s <;> simp [siblings,deeper,spine,triple,merged,e]
    | true => cases e : spine orderOps true f a s <;> simp [siblings,deeper,spine,triple,merged,e]

private theorem mergedWeight (rev : Bool) (a : Sides) (z : Fragment) : fragWeight (merged rev a z)=a.weight+fragWeight z := by
  cases rev <;> cases a <;> cases z <;> simp [merged,pairAt,tripleAt,fragWeight,Sides.weight,pair,triple,Tree.count] <;> omega
private theorem spineWeight {h} (rev : Bool) (f : ℕ) (x y : Node) (ok : Good orderOps (h+f) x) :
    fragWeight (spine orderOps rev f x y)=x.count+y.count := by
  induction f generalizing x with
  | zero => rfl
  | succ f ih => rw [←recover rev f x y ok,mergedWeight,ih _ (nextGood rev x ok)];have w:=weights rev x ok;omega
private theorem optCountCat {x y : Table} (gx : Sound orderOps x) (gy : Sound orderOps y) :
    optCount (cat orderOps x y)=optCount x+optCount y := by
  cases x with
  | none => simp [cat,optCount]
  | some a =>
    cases y with
    | none => simp [cat,optCount]
    | some b =>
      have aok := gx a (by simp);have bok := gy b (by simp)
      have finishCount (r : Bool) (z : Fragment) : (finish orderOps r z).count=fragWeight z := by
        cases z <;> cases r <;> simp [finish,pairAt,pair,Tree.count,fragWeight];omega
      change (join orderOps a b).count=a.count+b.count
      unfold join
      split
      · rename_i h;rw [finishCount];exact spineWeight (h:=b.height) _ _ a b (by convert aok using 1;omega)
      · rename_i h;rw [finishCount,spineWeight (h:=a.height) _ _ b a (by convert bok using 1;omega)];omega
private def Reads (B R top : ℕ) (s : NatState) (e : Expr) (x : Bin) : Prop := e.small R s.mem ∧ placed B R top s.mem (e.eval s.mem) x
private def Val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.small R s.mem ∧ e.eval s.mem=x
private theorem forkInfo {B R top ar l r} (s : NatState) (cap : top<R) (cf : l.raw.entries.length<R) (af : ar<R)
    (root : placed B R top s.mem (s.mem 38) (.fork ar l r)) :
    Reads B R top s (cell 38 5) l ∧ Reads B R top s (cell 38 6) r ∧ Val R s (cell 38 1) l.raw.entries.length ∧ Val R s (cell 38 7) ar := by
  obtain ⟨hb,he,fields,pl,pr⟩ := root
  have lb := (before _ pl).2;have rb := (before _ pr).2
  have c1 : s.mem (s.mem 38+1)=l.raw.entries.length := fields 1
  have c7 : s.mem (s.mem 38+7)=ar := fields 7
  have check (j : ℕ) (js : j<R) (val : s.mem (s.mem 38+j)<R) : (cell 38 j).small R s.mem :=
    ⟨⟨⟨Or.inl (by decide),by omega⟩,js⟩,Or.inr (by change 128 ≤ s.mem 38+j;omega),val⟩
  exact ⟨⟨check 5 (by omega) (by omega),pl⟩,⟨check 6 (by omega) (by omega),pr⟩,
    ⟨check 1 (by omega) (by omega),c1⟩,⟨check 7 (by omega) (by omega),c7⟩⟩
private theorem midInfo {B R top a b c} (s : NatState) (cap : top<R) (af : a.raw.entries.length<R) (bf : b.raw.entries.length<R)
    (root : placed B R top s.mem (s.mem 38) (.fork 3 a (.fork 2 b c))) :
    Reads B R top s (innerCell 38 5) b ∧ Reads B R top s (innerCell 38 6) c ∧ Val R s (innerCell 38 1) b.raw.entries.length := by
  have start := before _ root
  obtain ⟨sm,hb,he,fields,pl,pr⟩ := (forkInfo s cap af (by omega) root).2.1
  have lb := (before _ pl).2;have rb := (before _ pr).2
  have c1 : s.mem ((cell 38 6).eval s.mem+1)=b.raw.entries.length := fields 1
  have check (j : ℕ) (js : j<R) (val : s.mem ((cell 38 6).eval s.mem+j)<R) : (innerCell 38 j).small R s.mem :=
    ⟨⟨sm,js⟩,Or.inr (by change 128 ≤ (cell 38 6).eval s.mem+j;omega),val⟩
  exact ⟨⟨check 5 (by omega) (by omega),pl⟩,⟨check 6 (by omega) (by omega),pr⟩,⟨check 1 (by omega) (by omega),c1⟩⟩
private theorem someSound {h t} (ok : Good orderOps h t) : Sound orderOps (some t) := by
  intro x mem;obtain rfl := Option.mem_some_iff.mp mem;exact (htCount ok).1.symm ▸ ok
private theorem labels {h t} (ok : Good orderOps h t) : (encode t).raw.entries.length=t.count := by
  induction ok with
  | leaf e => cases e;rfl
  | @two _ a b _ _ ia ib => change ((encode a).raw.entries++(encode b).raw.entries).length=a.count+b.count;rw [List.length_append,ia,ib]
  | @three _ a b c _ _ _ ia ib ic => change ((encode a).raw.entries++((encode b).raw.entries++(encode c).raw.entries)).length=a.count+b.count+c.count;rw [List.length_append,List.length_append,ia,ib,ic,Nat.add_assoc]
private theorem viewRead {R B top h y} (t : Node) (s : NatState) (c : ChildView) (cg : c.value t=some y)
    (ok : Good orderOps (h+1) t) (cap : top<R) (cf : t.count<R) (root : placed B R top s.mem (s.mem 38) (encode t)) :
    Reads B R top s c.expr (encode y) ∧ Sound orderOps (some y) := by
  have p := before _ root
  cases ok with
  | @two _ a b ag bg =>
    change a.count+b.count<R at cf
    have ac := labels ag
    obtain ⟨l,r,_,_⟩ := forkInfo (ar:=2) (l:=encode a) (r:=encode b) s cap (by omega) (by omega) root
    cases c with
    | left => change some a=some y at cg;cases cg;exact ⟨l,someSound ag⟩
    | right => change some b=some y at cg;cases cg;exact ⟨r,someSound bg⟩
    | middle | last => cases cg
  | @three _ a b c ag bg cg' =>
    change a.count+b.count+c.count<R at cf
    have ac:=labels ag;have bc:=labels bg
    obtain ⟨l,r,_,_⟩ := forkInfo (ar:=3) (l:=encode a) (r:=.fork 2 (encode b) (encode c)) s cap (by omega) (by omega) root
    obtain ⟨mid,last,_⟩ := midInfo (a:=encode a) (b:=encode b) (c:=encode c) s cap (by omega) (by omega) root
    cases ‹ChildView› with
    | left => change some a=some y at cg;cases cg;exact ⟨l,someSound ag⟩
    | right => change some (pair orderOps b c)=some y at cg;cases cg;exact ⟨r,someSound (Good.two bg cg')⟩
    | middle => change some b=some y at cg;cases cg;exact ⟨mid,someSound bg⟩
    | last => change some c=some y at cg;cases cg;exact ⟨last,someSound cg'⟩

private def SoundTable (B R top : ℕ) (s : NatState) (T : SplitTable) :=
  ∀r,40≤r → r<64 → ∀x,T r=some x → Sound orderOps x ∧ optionPlaced B R top s r x
private theorem updateTable {B R top later s d T r v} (prior : SoundTable B R top s T) (le : top≤later)
    (ok : Sound orderOps v) (root : optionPlaced B R later d r v)
    (regs : ∀j,40≤j → j<64 → j≠r → d.mem j=s.mem j) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) :
    SoundTable B R later d (Function.update T r (some v)) := by
  intro j jl jh x e
  by_cases eq : j=r
  · subst j;rw [Function.update_self] at e;cases e;exact ⟨ok,root⟩
  · rw [Function.update_of_ne eq] at e
    have pr := prior j jl jh x e
    exact ⟨pr.1,optTransport x s d j j pr.2 le (regs _ jl jh eq) heap⟩
private theorem high {j} (jl : 33≤j) : j∉joinWorkRegs := by simp [joinWorkRegs];omega
private theorem action {R B top h} (t : Node) (T : SplitTable) (i : SplitAction) (s : NatState) (bf : B<R) (big : 128 ≤ top)
    (cf : t.count<R) (good : Good orderOps (h+1) t) (cap : top+41*i.bill T<R) (free : s.mem 6=top)
    (root : placed B R top s.mem (s.mem 38) (encode t)) (table : SoundTable B R top s T) (ok : i.valid R t T) :
    ∃ (cost words : ℕ) (d : NatState),cost≤60*i.bill T ∧ words≤41*i.bill T ∧ BEval R i.emit s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ SoundTable B R (top+words) d (i.next t T) ∧
      ∀j,j∉joinWorkRegs → j≠30 → j≠31 → j≠i.dest → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  cases i with
  | project c dst =>
    obtain ⟨⟨dl,dh⟩,isSome⟩ := ok
    change 40≤dst at dl;change dst<64 at dh
    obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp isSome
    obtain ⟨⟨sm,xr⟩,xg⟩ := viewRead t s c eq good (by omega) cf root
    let d := s.put dst (c.expr.eval s.mem)
    have frame (j : ℕ) (ne : j≠dst) : d.mem j=s.mem j := by simp [d,NatState.put,Function.update_of_ne ne]
    have out : optionPlaced B R top d dst (some x) := by
      change placed _ _ _ _ (d.mem dst) _
      rw [show d.mem dst=c.expr.eval s.mem by simp [d,NatState.put]];exact monotonePlaced _ xr le_rfl (fun j hj _ => frame _ (by omega))
    refine ⟨1,0,d,by change 1≤60;decide,by simp,.set sm,rfl,rfl,(frame 6 (by omega)).trans free,?_,fun j _ _ _ ne _ => frame j ne⟩
    simpa [SplitAction.next,SplitAction.dest,eq] using updateTable table le_rfl xg out (fun j _ _ => frame j) (fun j hj _ => frame j (by omega))
  | append a b dst =>
    obtain ⟨⟨dl,dh⟩,⟨al,ah⟩,⟨bl,bh⟩,x,y,hx,hy,width⟩ := ok
    change 40≤dst at dl;change dst<64 at dh
    obtain ⟨xg,xp⟩ := table _ al ah _ hx
    obtain ⟨yg,yp⟩ := table _ bl bh _ hy
    have bill : (SplitAction.append a b dst).bill T=joinCost x y := by simp [SplitAction.bill,hx,hy]
    rw [bill] at cap ⊢
    obtain ⟨n,w,d,nt,wt,act,di,do',d6,pl,g,df⟩ := catRun a b dst (by omega) ah (by omega) bh (by omega) dh x y s bf big cap width xg yg free xp yp
    have frame (j : ℕ) (nr : j∉joinWorkRegs) (j30 : j≠30) (j31 : j≠31) (ne : j≠dst) :
        (j<top ∨ top+w≤j) → d.mem j=s.mem j := df j (by simp [callRegisters,ne,j30,j31,nr])
    refine ⟨n,w,d,nt,wt,act,di,do',d6,?_,frame⟩
    simpa [SplitAction.next,SplitAction.dest,hx,hy] using updateTable table (show top≤top+w by omega) g pl
      (fun j jl jh ne => frame j (high (by omega)) (by omega) (by omega) ne (Or.inl (by omega)))
      (fun j hj ht => frame j (high (by omega)) (by omega) (by omega) (by omega) (Or.inl ht))

private theorem compilePlan {R B h} (prog : List SplitAction) (t : Node) (T : SplitTable) (s : NatState) (top : ℕ)
    (bf : B<R) (big : 128 ≤ top) (cf : t.count<R) (good : Good orderOps (h+1) t)
    (cap : top+41*SplitPlan.bill t T prog<R) (free : s.mem 6=top) (root : placed B R top s.mem (s.mem 38) (encode t))
    (table : SoundTable B R top s T) (ok : SplitPlan.valid R t T prog) :
    ∃ (cost words : ℕ) (d : NatState),cost≤60*SplitPlan.bill t T prog ∧ words≤41*SplitPlan.bill t T prog ∧
      BEval R (SplitPlan.emit prog) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧
      SoundTable B R (top+words) d (SplitPlan.run t T prog) ∧
      ∀j,j∉joinWorkRegs → j≠30 → j≠31 → j∉prog.map SplitAction.dest → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  induction prog generalizing T s top with
  | nil => exact ⟨0,0,s,Nat.zero_le _,Nat.zero_le _,.skip _,rfl,rfl,free,table,fun _ _ _ _ _ _ => rfl⟩
  | cons i is ih =>
    simp only [SplitPlan.bill] at cap ⊢
    obtain ⟨n,w,u,nt,wt,one,ui,uo,u6,ut,uf⟩ := action t T i s bf big cf good (by omega) free root table ok.1
    have dl := ok.1.1.1
    have dh := ok.1.1.2
    have heap (j : ℕ) (hj : 128 ≤ j) (ht : j<top) : u.mem j=s.mem j :=
      uf j (high (by omega)) (by omega) (by omega) (by omega) (Or.inl ht)
    have uroot : placed B R (top+w) u.mem (u.mem 38) (encode t) := by
      rw [uf 38 (high (by decide)) (by decide) (by decide) (by omega) (Or.inl (by omega))]
      exact monotonePlaced _ root (by omega) heap
    obtain ⟨m,v,d,mt,vt,tail,di,do',d6,dt,df⟩ := ih (i.next t T) u (top+w) (by omega) (by omega) u6 uroot ut ok.2
    refine ⟨_,w+v,d,by omega,by omega,.seq one tail,di.trans ui,do'.trans uo,by simpa [Nat.add_assoc] using d6,
      by simpa [SplitPlan.run,Nat.add_assoc] using dt,?_⟩
    intro j nr n30 n31 nd range
    simp only [List.map_cons,List.mem_cons,not_or] at nd
    exact (df _ nr n30 n31 nd.2 (by omega)).trans (uf _ nr n30 n31 nd.1 (by omega))

private def originalChild (t : Node) (i : ℕ) : Node := match t with
  | x@(.leaf ..) => x
  | .two _ _ _ a b => if i=0 then a else b
  | .three _ _ _ a b c => if i=0 then a else if i=1 then b else c
private def planFor (t : Node) (i : ℕ) : List SplitAction := if i=0 then SplitPlan.rightCut else match t with
  | .three .. => if i=1 then SplitPlan.middleCut else SplitPlan.lastCut
  | _ => SplitPlan.leftCut
private def initial (z : Table×Table) (j : ℕ) : Option Table := if j=40 then some z.1 else if j=41 then some z.2 else none
private theorem equalPair {h a b} (ag : Good orderOps h a) (bg : Good orderOps h b) :
    cat orderOps (some a) (some b)=some (pair orderOps a b) ∧ joinCost (some a) (some b)=1 := by
  have eq := (htCount ag).1.trans (htCount bg).1.symm
  simp [cat,join,joinCost,eq,spine,finish,pairAt]
private theorem optSome (t : Node) : optCount (some t)=t.count := rfl
private theorem pairCount (a b : Node) : (pair orderOps a b).count=a.count+b.count := rfl
private theorem eqLeft (a b : Node) : (pair orderOps a b).height=a.height+1 := rfl
private theorem symbolic {h R} (t : Node) (i : ℕ) (z : Table×Table) (good : Good orderOps (h+1) t)
    (cap : t.count<R) (cover : optCount z.1+optCount z.2=(originalChild t i).count) :
    SplitPlan.valid R t (initial z) (planFor t i) ∧
      SplitPlan.run t (initial z) (planFor t i) 40=some (mergeCut t i z).1 ∧
      SplitPlan.run t (initial z) (planFor t i) 41=some (mergeCut t i z).2 ∧
      SplitPlan.bill t (initial z) (planFor t i)≤3*mergeCharge t i z := by
  cases good with
  | @two _ a b ag bg =>
    change a.count+b.count<R at cap
    by_cases q : i=0
    · simp [originalChild,pair,q] at cover
      simp [planFor,pair,q,SplitPlan.rightCut,SplitPlan.valid,SplitAction.valid,SplitAction.dest,ChildView.value,
        SplitAction.next,SplitPlan.run,SplitPlan.bill,SplitAction.bill,initial,Function.update,mergeCut,mergeCharge,optSome]
      omega
    · simp [originalChild,pair,q] at cover
      simp [planFor,pair,q,SplitPlan.leftCut,SplitPlan.valid,SplitAction.valid,SplitAction.dest,ChildView.value,
        SplitAction.next,SplitPlan.run,SplitPlan.bill,SplitAction.bill,initial,Function.update,mergeCut,mergeCharge,optSome]
      omega
  | @three _ a b c ag bg cg =>
    change a.count+b.count+c.count<R at cap
    by_cases q : i=0
    · simp [originalChild,triple,q] at cover
      simp [planFor,triple,q,SplitPlan.rightCut,SplitPlan.valid,SplitAction.valid,SplitAction.dest,ChildView.value,
        SplitAction.next,SplitPlan.run,SplitPlan.bill,SplitAction.bill,initial,Function.update,mergeCut,mergeCharge,optSome,pairCount]
      omega
    · by_cases u : i=1
      · simp [originalChild,triple,u] at cover
        simp [planFor,triple,u,SplitPlan.middleCut,SplitPlan.valid,SplitAction.valid,SplitAction.dest,ChildView.value,
          SplitAction.next,SplitPlan.run,SplitPlan.bill,SplitAction.bill,initial,Function.update,mergeCut,mergeCharge,optSome]
        omega
      · simp [originalChild,triple,q,u] at cover
        obtain ⟨eq,cost⟩ := equalPair ag bg
        simp [planFor,triple,q,u,SplitPlan.lastCut,SplitPlan.valid,SplitAction.valid,SplitAction.dest,ChildView.value,
          SplitAction.next,SplitPlan.run,SplitPlan.bill,SplitAction.bill,initial,Function.update,mergeCut,mergeCharge,optSome,pairCount,eq,cost]
        omega
private theorem oldPopulation {h} (t : Node) (i : ℕ) (z : Table×Table) (g : Good orderOps (h+1) t)
    (gl : Sound orderOps z.1) (gr : Sound orderOps z.2) (cover : optCount z.1+optCount z.2=(originalChild t i).count) :
    optCount (mergeCut t i z).1+optCount (mergeCut t i z).2=t.count := by
  cases g with
  | @two _ a b ag bg =>
    by_cases zero : i=0
    · simp [originalChild,pair,zero] at cover
      simp only [pair,mergeCut,if_pos zero];rw [optCountCat gr (someSound bg),optSome];change _=a.count+b.count;omega
    · simp [originalChild,pair,zero] at cover
      simp only [pair,mergeCut,if_neg zero];rw [optCountCat (someSound ag) gl,optSome];change _=a.count+b.count;omega
  | @three _ a b c ag bg cg =>
    by_cases zero : i=0
    · simp [originalChild,triple,zero] at cover
      simp only [triple,mergeCut,if_pos zero];rw [optCountCat gr (someSound (Good.two bg cg)),optSome,pairCount];change _=a.count+b.count+c.count;omega
    · by_cases one : i=1
      · simp [originalChild,triple,one] at cover
        simp only [triple,mergeCut,if_neg zero,if_pos one];rw [optCountCat (someSound ag) gl,optCountCat gr (someSound cg),optSome,optSome];change _=a.count+b.count+c.count;omega
      · simp [originalChild,triple,zero,one] at cover
        simp only [triple,mergeCut,if_neg zero,if_neg one];rw [optCountCat (someSound (Good.two ag bg)) gl,optSome,pairCount];change _=a.count+b.count+c.count;omega

private def parentWrites : Finset ℕ := {6,7,8,9,14,15,16,17,19,20,21,22,26,27,28,30,31,40,41,42,43}
private def Both (B R top : ℕ) (s : NatState) (p : Table×Table) :=
  optionPlaced B R top s 40 p.1 ∧ optionPlaced B R top s 41 p.2
private def SoundBoth (p : Table×Table) := Sound orderOps p.1 ∧ Sound orderOps p.2
private theorem initialOk {B R top s z} (ok : SoundBoth z) (p : Both B R top s z) : SoundTable B R top s (initial z) := by
  intro j _ _ x e
  by_cases a : j=40
  · subst j;change some z.1=some x at e;cases e;exact ⟨ok.1,p.1⟩
  by_cases b : j=41
  · subst j;change some z.2=some x at e;cases e;exact ⟨ok.2,p.2⟩
  simp [initial,a,b] at e
private theorem chargePos (t : Node) (i : ℕ) (z : Table×Table) : 1 ≤ mergeCharge t i z := by cases t <;> simp [mergeCharge]
private theorem destinations {j} (t : Node) (i : ℕ) (nr : j∉parentWrites) :
    j∉joinWorkRegs ∧ j≠30 ∧ j≠31 ∧ j∉(planFor t i).map SplitAction.dest := by
  simp [parentWrites] at nr
  have jn : j∉joinWorkRegs := by simp [joinWorkRegs];tauto
  refine ⟨jn,by tauto,by tauto,?_⟩
  by_cases a : i=0
  · simp [planFor,a,SplitPlan.rightCut,SplitAction.dest];tauto
  · cases t <;> by_cases b : i=1 <;>
      simp [planFor,a,b,SplitPlan.leftCut,SplitPlan.middleCut,SplitPlan.lastCut,SplitAction.dest] <;> tauto
private theorem guardPlan {B R top h n i} (t : Node) (s d : NatState) (good : Good orderOps (h+1) t)
    (cap : top<R) (cf : t.count<R) (slot : s.mem 37=i) (slotFit : i<R) (root : placed B R top s.mem (s.mem 38) (encode t))
    (act : BEval R (SplitPlan.emit (planFor t i)) s n d) : ∃k,k≤n+3 ∧ BEval R splitParent s k d := by
  have p := before _ root
  have sr : (reg 37).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  have t1 : (1 : Expr).small R s.mem := by change 1<R;omega
  have t2 : (2 : Expr).small R s.mem := by change 2<R;omega
  have t3 : (3 : Expr).small R s.mem := by change 3<R;omega
  by_cases z : i=0
  · simp [planFor,z] at act
    exact ⟨_,by omega,.yes ⟨sr,t1⟩ (by change s.mem 37<1;omega) act⟩
  · cases good with
    | @two _ a b ag bg =>
      have ac := labels ag;change a.count+b.count<R at cf
      have deg := (forkInfo (ar:=2) (l:=encode a) (r:=encode b) s cap (by omega) (by omega) root).2.2.2
      simp [planFor,z,pair] at act
      exact ⟨_,by omega,.no ⟨sr,t1⟩ (by change 1 ≤ s.mem 37;omega) (.yes ⟨deg.1,t3⟩ (by rw [deg.2];change 2<3;decide) act)⟩
    | @three _ a b c ag bg cg =>
      have ac:=labels ag;change a.count+b.count+c.count<R at cf
      have deg := (forkInfo (ar:=3) (l:=encode a) (r:=.fork 2 (encode b) (encode c)) s cap (by omega) (by omega) root).2.2.2
      have dc : (3 : Expr).eval s.mem≤(cell 38 7).eval s.mem := by rw [deg.2];change 3≤3;decide
      by_cases m : i=1
      · simp [planFor,triple,m] at act
        exact ⟨_,by omega,.no ⟨sr,t1⟩ (by change 1 ≤ s.mem 37;omega)
          (.no ⟨deg.1,t3⟩ dc (.yes ⟨sr,t2⟩ (by change s.mem 37<2;omega) act))⟩
      · simp [planFor,triple,z,m] at act
        exact ⟨_,by omega,.no ⟨sr,t1⟩ (by change 1 ≤ s.mem 37;omega)
          (.no ⟨deg.1,t3⟩ dc (.no ⟨sr,t2⟩ (by change 2 ≤ s.mem 37;omega) act))⟩
private theorem layer {R B top h} (t : Node) (i : ℕ) (z : Table×Table) (s : NatState) (bf : B<R) (big : 128 ≤ top)
    (good : Good orderOps (h+1) t) (cf : t.count<R) (cap : top+123*mergeCharge t i z<R) (free : s.mem 6=top)
    (slot : s.mem 37=i) (slotFit : i<R) (root : placed B R top s.mem (s.mem 38) (encode t)) (ok : SoundBoth z) (p : Both B R top s z)
    (cover : optCount z.1+optCount z.2=(originalChild t i).count) :
    ∃ (cost words : ℕ) (d : NatState),cost≤183*mergeCharge t i z ∧ words≤123*mergeCharge t i z ∧ BEval R splitParent s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ Both B R (top+words) d (mergeCut t i z) ∧
      SoundBoth (mergeCut t i z) ∧ optCount (mergeCut t i z).1+optCount (mergeCut t i z).2=t.count ∧
      ∀j,j∉parentWrites → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  obtain ⟨valid,outl,outr,bill⟩ := symbolic t i z good cf cover
  obtain ⟨n,w,d,nt,wt,act,di,do',d6,tab,df⟩ := compilePlan (planFor t i) t (initial z) s top bf big cf good (by omega) free root (initialOk ok p) valid
  obtain ⟨k,kt,run⟩ := guardPlan t s d good (by omega) cf slot slotFit root act
  have pos := chargePos t i z
  have left := tab 40 (by decide) (by decide) _ outl
  have right := tab 41 (by decide) (by decide) _ outr
  refine ⟨k,w,d,by omega,by omega,run,di,do',d6,⟨left.2,right.2⟩,⟨left.1,right.1⟩,oldPopulation t i z good ok.1 ok.2 cover,?_⟩
  intro j nr range
  obtain ⟨jn,n30,n31,nd⟩ := destinations t i nr
  exact df j jn n30 n31 nd range

private theorem keepBoth {R B top later s d z} (p : Both B R top s z) (le : top≤later)
    (r40 : d.mem 40=s.mem 40) (r41 : d.mem 41=s.mem 41) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : Both B R later d z :=
  ⟨optTransport _ _ _ _ _ p.1 le r40 heap,optTransport _ _ _ _ _ p.2 le r41 heap⟩

private theorem stackMove {B R top later m m' p} (xs : List (Node×ℕ)) (ok : rankStack B R top m p xs)
    (le : top≤later) (same : ∀j,128 ≤ j → j<top → m' j=m j) : rankStack B R later m' p xs := by
  induction xs generalizing p with
  | nil => exact ok
  | cons a ts ih =>
    obtain ⟨tree,slot⟩ := a
    obtain ⟨hb,he,tag,h,s⟩ := ok
    refine ⟨hb,by omega,(same _ (by omega) (by omega)).trans tag,?_,?_⟩
    · rw [same (p+1) (by omega) (by omega)];exact monotonePlaced _ h le same
    · rw [same p hb (by omega)];exact ih s
private theorem stackFits {B R top m p} (xs : List (Node×ℕ)) (ok : rankStack B R top m p xs) : p≤top := by
  cases xs with | nil => change p=0 at ok;omega | cons a es => exact (Nat.le_add_right p 3).trans ok.2.1

private theorem pop {R B top h} (t : Node) (i : ℕ) (ps : List (Node×ℕ)) (z : Table×Table) (s : NatState) (bf : B<R)
    (good : Good orderOps (h+1) t) (cf : t.count<R) (cap : top+123*mergeCharge t i z<R) (free : s.mem 6=top)
    (slotFit : i<R) (st : rankStack B R top s.mem (s.mem 34) ((t,i)::ps)) (ok : SoundBoth z) (p : Both B R top s z)
    (cover : optCount z.1+optCount z.2=(originalChild t i).count) :
    ∃ (cost words : ℕ) (d : NatState),cost≤186*mergeCharge t i z ∧ words≤123*mergeCharge t i z ∧ BEval R splitPop s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ Both B R (top+words) d (mergeCut t i z) ∧
      SoundBoth (mergeCut t i z) ∧ optCount (mergeCut t i z).1+optCount (mergeCut t i z).2=t.count ∧
      rankStack B R (top+words) d.mem (d.mem 34) ps ∧ ∀j,j∉splitRegisters → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  obtain ⟨lo,hi,tag,root,rest⟩ := st
  let parent := s.mem (s.mem 34+1)
  let prev := s.mem (s.mem 34)
  let u := s.put 38 parent
  let v := u.put 37 i
  let y := v.put 34 prev
  have pfit := (before _ root).2
  have qfit := stackFits ps rest
  have uf (j : ℕ) (ne : j≠38) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne ne]
  have vf (j : ℕ) (j37 : j≠37) (j38 : j≠38) : v.mem j=s.mem j := by simp [v,NatState.put,Function.update_of_ne j37,uf j j38]
  have keep (j : ℕ) (j34 : j≠34) (j37 : j≠37) (j38 : j≠38) : y.mem j=s.mem j := by simp [y,NatState.put,Function.update_of_ne j34,vf j j37 j38]
  have up : u.mem 34=s.mem 34 := uf _ (by decide)
  have vp : v.mem 34=s.mem 34 := vf _ (by decide) (by decide)
  have ut : u.mem (u.mem 34+2)=i := by rw [up,uf _ (by omega)];exact tag
  have vq : v.mem (v.mem 34)=prev := by rw [vp];exact vf _ (by omega) (by omega)
  have y37 : y.mem 37=i := by simp [y,v,NatState.put]
  have y38 : y.mem 38=parent := by simp [y,v,u,NatState.put]
  have y34 : y.mem 34=prev := by simp [y,NatState.put]
  have heap (j : ℕ) (hj : 128 ≤ j) (_ : j<top) : y.mem j=s.mem j := keep j (by omega) (by omega) (by omega)
  have first : BEval R (.set 38 (.load (reg 34+1))) s 1 u := .set
    ⟨⟨⟨Or.inl (by decide),by omega⟩,by change 1<R;omega⟩,Or.inr (by change 128 ≤ s.mem 34+1;omega),
      by change s.mem (s.mem 34+1)<R;omega⟩
  have second : BEval R (.set 37 (.load (reg 34+2))) u 1 v := by
    change BEval _ _ _ _ (u.put 37 i);rw [←ut]
    exact .set ⟨⟨⟨Or.inl (by decide),by omega⟩,by change 2<R;omega⟩,Or.inr (by change 128 ≤ u.mem 34+2;omega),by change u.mem (u.mem 34+2)<R;omega⟩
  have third : BEval R (.set 34 (.load (reg 34))) v 1 y := by
    change BEval _ _ _ _ (v.put 34 prev);rw [←vq]
    exact .set ⟨⟨Or.inl (by decide),by omega⟩,Or.inr (by change 128 ≤ v.mem 34;omega),by change v.mem (v.mem 34)<R;change prev≤top at qfit;omega⟩
  have old : placed B R top y.mem (y.mem 38) (encode t) := by rw [y38];exact monotonePlaced _ root le_rfl heap
  have live := keepBoth p le_rfl (keep 40 (by decide) (by decide) (by decide)) (keep 41 (by decide) (by decide) (by decide)) heap
  obtain ⟨n,w,d,nt,wt,act,di,do',d6,pl,g,size,df⟩ := layer t i z y bf (by omega) good cf cap
    ((keep 6 (by decide) (by decide) (by decide)).trans free) y37 slotFit old ok live cover
  have d34 := (df 34 (by decide) (Or.inl (by omega))).trans y34
  have pos := chargePos t i z
  refine ⟨_,w,d,by omega,wt,.seq first (.seq second (.seq third act)),di,do',d6,pl,g,size,?_,?_⟩
  · rw [d34];exact stackMove ps rest (by omega) (fun j hj lt => (df _ (by simp [parentWrites];omega) (Or.inl lt)).trans (heap j hj lt))
  · intro j nr range
    simp [splitRegisters,joinWorkRegs] at nr
    exact (df _ (by simp [parentWrites];tauto) range).trans (keep j (by tauto) (by tauto) (by tauto))

private def folded (z : Table×Table) : List (Node×ℕ) → Table×Table
  | [] => z | (t,i)::ts => folded (mergeCut t i z) ts
private def spent (z : Table×Table) : List (Node×ℕ) → ℕ
  | [] => 0 | (t,i)::ts => mergeCharge t i z+spent (mergeCut t i z) ts
private def endNode (x : Node) : List (Node×ℕ) → Node
  | [] => x | (t,_)::ts => endNode t ts
private def linked (R h : ℕ) (x : Node) : List (Node×ℕ) → Prop
  | [] => True | (t,i)::ts => Good orderOps (h+1) t ∧ t.count<R ∧ i≤2 ∧ originalChild t i=x ∧ linked R (h+1) t ts
private theorem foldSnoc (ps : List (Node×ℕ)) (z : Table×Table) (t : Node) (i : ℕ) :
    folded z (ps++[(t,i)])=mergeCut t i (folded z ps) ∧ spent z (ps++[(t,i)])=spent z ps+mergeCharge t i (folded z ps) := by
  induction ps generalizing z with
  | nil => exact ⟨rfl,by simp [spent,folded]⟩
  | cons p ps ih =>
    obtain ⟨x,j⟩:=p
    have g:=ih (mergeCut x j z)
    exact ⟨g.1,by simp only [List.cons_append,spent,folded,g.2,Nat.add_assoc]⟩
private theorem endSnoc (ps : List (Node×ℕ)) (x t : Node) (i : ℕ) : endNode x (ps++[(t,i)])=t := by
  induction ps generalizing x with | nil => rfl | cons p ps ih => exact ih _
private theorem linkSnoc {R} (ps : List (Node×ℕ)) (h : ℕ) (x t : Node) (i : ℕ) (old : linked R h x ps)
    (ok : Good orderOps (h+ps.length+1) t) (size : t.count<R) (slot : i≤2) (child : originalChild t i=endNode x ps) : linked R h x (ps++[(t,i)]) := by
  induction ps generalizing h x with
  | nil => exact ⟨ok,size,slot,child,trivial⟩
  | cons p ps ih =>
    obtain ⟨y,j⟩:=p
    refine ⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,ih _ _ old.2.2.2.2 ?_ child⟩
    convert ok using 1;simp only [List.length_cons];omega
private theorem childFacts {h} (n : ℕ) (t : Node) (ok : Good orderOps (h+1) t) :
    let ch:=rankChild n t
    Good orderOps h ch.tree ∧ ch.slot≤2 ∧ ch.tree.count≤t.count ∧ originalChild t ch.slot=ch.tree := by
  cases ok with
  | @two _ a b ag bg =>
    by_cases q : n≤a.count
    · simp only [pair,rankChild,if_pos q]; exact ⟨ag,by decide,by change a.count≤a.count+b.count;omega,rfl⟩
    · simp only [pair,rankChild,if_neg q]; exact ⟨bg,by decide,by change b.count≤a.count+b.count;omega,rfl⟩
  | @three _ a b c ag bg cg =>
    by_cases q : n≤a.count
    · simp only [triple,rankChild,if_pos q];exact ⟨ag,by decide,by change a.count≤a.count+b.count+c.count;omega,rfl⟩
    · by_cases w : n-a.count≤b.count
      · simp only [triple,rankChild,if_neg q,if_pos w];exact ⟨bg,by decide,by change b.count≤a.count+b.count+c.count;omega,rfl⟩
      · simp only [triple,rankChild,if_neg q,if_neg w];exact ⟨cg,by decide,by change c.count≤a.count+b.count+c.count;omega,rfl⟩
private theorem splitEquation {h} (n : ℕ) (t : Node) (ok : Good orderOps (h+1) t) :
    let ch := rankChild n t
    let z := split orderOps ch.tree ch.rank
    mergeCut t ch.slot z=split orderOps t n ∧
      splitCost orderOps ch.tree ch.rank+mergeCharge t ch.slot z=splitCost orderOps t n := by
  cases ok with
  | @two _ a b ag bg =>
    by_cases q : n≤a.count
    · cases e : split orderOps a n with | mk l r => simp [rankChild,pair,q,split,splitCost,mergeCut,mergeCharge,e];omega
    · cases e : split orderOps b (n-a.count) with | mk l r => simp [rankChild,pair,q,split,splitCost,mergeCut,mergeCharge,e];omega
  | @three _ a b c ag bg cg =>
    by_cases q : n≤a.count
    · cases e : split orderOps a n with | mk l r => simp [rankChild,triple,q,split,splitCost,mergeCut,mergeCharge,e];omega
    · by_cases w : n-a.count≤b.count
      · have nw : n≤a.count+b.count := by omega
        cases e : split orderOps b (n-a.count) with | mk l r => simp [rankChild,triple,q,w,nw,split,splitCost,mergeCut,mergeCharge,e];omega
      · have nw : ¬n≤a.count+b.count := by omega
        cases e : split orderOps c (n-a.count-b.count) with | mk l r => simp [rankChild,triple,q,w,nw,split,splitCost,mergeCut,mergeCharge,e];omega
private theorem path {R} (h : ℕ) (t : Node) (n : ℕ) (ok : Good orderOps h t) (space : t.count<R) :
    let v := rankRoute h t n
    let z := floorLeaves v.rank v.focus
    Good orderOps 0 v.focus ∧ v.parents.length=h ∧ linked R 0 v.focus v.parents ∧ endNode v.focus v.parents=t ∧
      folded z v.parents=split orderOps t n ∧ spent z v.parents+1=splitCost orderOps t n := by
  induction h generalizing t n with
  | zero =>
    refine ⟨ok,rfl,trivial,rfl,?_,?_⟩
    · cases ok with | leaf x => rfl
    · cases ok with | leaf x => rfl
  | succ h ih =>
    obtain ⟨good,slot,bound,child⟩ := childFacts n t ok
    have z := ih (rankChild n t).tree (rankChild n t).rank good (by omega)
    obtain ⟨fg,plen,ready,eNode,eq,cost⟩ := z
    let route := rankRoute h (rankChild n t).tree (rankChild n t).rank
    have ends := foldSnoc route.parents (floorLeaves route.rank route.focus) t (rankChild n t).slot
    obtain ⟨recEq,recCost⟩ := splitEquation n t ok
    change folded (floorLeaves route.rank route.focus) route.parents=_ at eq
    change spent (floorLeaves route.rank route.focus) route.parents+1=_ at cost
    change route.parents.length=h at plen
    change endNode route.focus route.parents=_ at eNode
    change linked R 0 route.focus route.parents at ready
    change _ ∧ (route.parents++[_]).length=_ ∧ linked _ _ _ (route.parents++[_]) ∧ endNode _ (route.parents++[_])=_ ∧
      folded _ (route.parents++[_])=_ ∧ spent _ (route.parents++[_])+1=_
    refine ⟨fg,by simp [plen],linkSnoc _ 0 _ _ _ ready (by simpa [plen] using ok) space slot (child.trans eNode.symm),endSnoc ..,?_,?_⟩
    · change folded (floorLeaves route.rank route.focus) (route.parents++[(t,(rankChild n t).slot)])=_
      rw [ends.1,eq];exact recEq
    · change spent (floorLeaves route.rank route.focus) (route.parents++[(t,(rankChild n t).slot)])+1=_
      rw [ends.2,eq];omega

private theorem upLoop {R B} (ps : List (Node×ℕ)) (top h : ℕ) (x : Node) (z : Table×Table) (s : NatState) (bf : B<R)
    (big : 128 ≤ top) (cap : top+123*spent z ps<R) (free : s.mem 6=top) (ready : linked R h x ps)
    (st : rankStack B R top s.mem (s.mem 34) ps) (ok : SoundBoth z) (p : Both B R top s z) (cov : optCount z.1+optCount z.2=x.count) :
    ∃ (cost words : ℕ) (d : NatState),cost≤187*spent z ps+1 ∧ words≤123*spent z ps ∧ BEval R splitAscent s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ Both B R (top+words) d (folded z ps) ∧
      SoundBoth (folded z ps) ∧ optCount (folded z ps).1+optCount (folded z ps).2=(endNode x ps).count ∧
      ∀j,j∉splitRegisters → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  induction ps generalizing top h x z s with
  | nil =>
    change s.mem 34=0 at st
    exact ⟨1,0,s,by change 1≤1;decide,Nat.zero_le _,.stop ⟨by change 0<R;omega,⟨Or.inl (by decide),by omega⟩⟩
      (by change s.mem 34≤0;omega),rfl,rfl,free,p,ok,cov,fun _ _ _ => rfl⟩
  | cons a ps ih =>
    obtain ⟨t,i⟩:=a
    obtain ⟨good,cf,slot,child,ready⟩:=ready
    have hb := st.1
    have hl := stackFits ((t,i)::ps) st
    have charge := chargePos t i z
    simp only [spent] at cap ⊢
    obtain ⟨m,w,u,mt,wt,one,ui,uo,u6,up,ug,size,us,uf⟩ := pop t i ps z s bf good cf (by omega) free (by omega) st ok p (child ▸ cov)
    obtain ⟨n,v,d,nt,vt,rest,di,do',d6,dp,dg,popn,df⟩ := ih (top+w) (h+1) t (mergeCut t i z) u
      (by omega) (by omega) u6 ready us ug up size
    refine ⟨_,w+v,d,by omega,by omega,.more ⟨by change 0<R;omega,⟨Or.inl (by decide),by omega⟩⟩
      (by change 0<s.mem 34;omega) one rest,di.trans ui,do'.trans uo,by simpa [Nat.add_assoc] using d6,
      by simpa [folded,Nat.add_assoc] using dp,dg,popn,?_⟩
    intro j nr range
    exact (df _ nr (by omega)).trans (uf _ nr (by omega))

private theorem fringe {R B top} (s : NatState) (x : Node) (n : ℕ) (root : placed B R top s.mem (s.mem 38) (encode x))
    (reg : s.mem 35=n) (nf : n<R) (cap : top<R) :
    ∃ d : NatState,BEval R fringeProgram s 3 d ∧ d.input=s.input ∧ d.output=s.output ∧ Both B R top d (floorLeaves n x) ∧
      ∀j,j≠40 → j≠41 → d.mem j=s.mem j := by
  have p := before _ root
  have sm : (RangeTree.RAM.Expr.reg 35).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  have ptr : (RangeTree.RAM.Expr.reg 38).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  have zr : (0 : Expr).small R s.mem := by change 0<R;omega
  by_cases z : n=0
  · let u := s.put 40 0
    let d := u.put 41 (s.mem 38)
    have u38 : u.mem 38=s.mem 38 := by simp [u,NatState.put]
    have f (j : ℕ) (j40 : j≠40) (j41 : j≠41) : d.mem j=s.mem j := by simp [d,u,NatState.put,Function.update_of_ne,j40,j41]
    have second : BEval R (.set 41 (Expr.reg 38)) u 1 d := by
      change BEval _ _ _ _ (u.put 41 (s.mem 38));rw [←u38];exact .set ⟨Or.inl (by decide),by omega⟩
    have first : BEval R (.set 40 0) s 1 u := .set zr
    have exec : BEval R fringeProgram s 3 d := Executes.no (a:=(0 : Expr)) (b:=Expr.reg 35) (s:=s) ⟨zr,sm⟩ (by change s.mem 35≤0;omega) (.seq first second)
    refine ⟨d,exec,rfl,rfl,?_,f⟩
    rw [floorLeaves,if_pos z]
    refine ⟨by change d.mem 40=0;simp [d,u,NatState.put],?_⟩
    exact optTransport (some x) s d 38 41 root le_rfl (by simp [d,NatState.put]) (fun j hj _ => f j (by omega) (by omega))
  · let u := s.put 40 (s.mem 38)
    let d := u.put 41 0
    have f (j : ℕ) (j40 : j≠40) (j41 : j≠41) : d.mem j=s.mem j := by simp [d,u,NatState.put,Function.update_of_ne,j40,j41]
    have first : BEval R (.set 40 (Expr.reg 38)) s 1 u := .set ptr
    have second : BEval R (.set 41 0) u 1 d := .set (by change 0<R;omega)
    refine ⟨d,.yes ⟨zr,sm⟩ (by change 0<s.mem 35;omega) (.seq first second),rfl,rfl,?_,f⟩
    rw [floorLeaves,if_neg z]
    exact ⟨optTransport (some x) s d 38 40 root le_rfl (by simp [d,u,NatState.put]) (fun j hj _ => f j (by omega) (by omega)),
      by change d.mem 41=0;simp [d,NatState.put]⟩
private theorem seedSound {x h} (n : ℕ) (good : Good orderOps h x) : SoundBoth (floorLeaves n x) ∧
    optCount (floorLeaves n x).1+optCount (floorLeaves n x).2=x.count := by
  have noneGood : Sound orderOps (none : Table) := by simp [Sound]
  by_cases z : n=0
  · rw [floorLeaves,if_pos z];exact ⟨⟨noneGood,someSound good⟩,by simp [optCount]⟩
  · rw [floorLeaves,if_neg z];exact ⟨⟨someSound good,noneGood⟩,by simp [optCount]⟩

private theorem ordBound (h : ℕ) (t : Node) (n : ℕ) : (rankRoute h t n).rank≤n := by
  have pick (x : Node) (r : ℕ) : (rankChild r x).rank≤r := by
    cases x with
    | leaf => exact le_rfl
    | two _ _ _ a b => by_cases q : r≤a.count <;> simp [rankChild,q]
    | three _ _ _ a b c => by_cases q : r≤a.count <;> by_cases k : r-a.count≤b.count <;> simp [rankChild,q,k];omega
  induction h generalizing t n with | zero => exact le_rfl | succ h ih => exact (ih _ _).trans (pick t n)
private theorem catRoom : nativeCat.room := ⟨⟨by decide,by decide⟩,⟨⟨by decide,by decide⟩,ownedJoin.2,
    ⟨by decide,by decide⟩⟩,⟨by decide,by decide⟩⟩
private theorem callRoom (a b d : ℕ) (dh : d<64) : (catCall a b d).room :=
    ⟨⟨by decide,by change 64+1≤128;decide⟩,⟨by decide,by change 64+1≤128;decide⟩,catRoom,dh,by decide⟩
private theorem static : nativeSplit.room := by
  have progRoom (xs : List SplitAction) (limit : ∀i∈xs,i.dest<64) : (SplitPlan.emit xs).room := by
    induction xs with
    | nil => trivial
    | cons i is ih =>
      refine ⟨?_,ih (fun a ha => limit a (by simp [ha]))⟩
      have dst := limit i (by simp)
      cases i with
      | append a b d => exact callRoom a b d dst
      | project c d => exact ⟨dst,by cases c <;> decide⟩
  have r : (SplitPlan.emit SplitPlan.rightCut).room := progRoom _ (by intro i hi;simp [SplitPlan.rightCut] at hi;rcases hi with rfl|rfl <;> decide)
  have l : (SplitPlan.emit SplitPlan.leftCut).room := progRoom _ (by intro i hi;simp [SplitPlan.leftCut] at hi;rcases hi with rfl|rfl <;> decide)
  have m : (SplitPlan.emit SplitPlan.middleCut).room := progRoom _ (by intro i hi;simp [SplitPlan.middleCut] at hi;rcases hi with rfl|rfl|rfl|rfl <;> decide)
  have c : (SplitPlan.emit SplitPlan.lastCut).room := progRoom _ (by intro i hi;simp [SplitPlan.lastCut] at hi;rcases hi with rfl|rfl|rfl|rfl <;> decide)
  have parent : splitParent.room := ⟨⟨by decide,by decide⟩,r,⟨by decide,by decide⟩,l,⟨by decide,by decide⟩,m,c⟩
  have pop : splitPop.room := ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,parent⟩
  have leaf : fringeProgram.room := by dsimp [fringeProgram,Cmd.room,Expr.need];decide
  exact ⟨⟨by decide,by decide⟩,OwnedRank.checked.2,leaf,⟨by decide,by decide⟩,pop⟩

private theorem splitProof : NativeRankSplitSpec := by
  refine ⟨?_,static⟩
  intro R B top n h t s bf cap cf nf good free nr root
  have p := before _ root
  have big : 128 ≤ top := by omega
  let u := s.put 34 0
  have uf (j : ℕ) (ne : j≠34) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne ne]
  have init : BEval R (.set 34 0) s 1 u := .set (by change 0<R;omega)
  have old : placed B R top u.mem (u.mem 38) (encode t) := by rw [uf 38 (by decide)];exact monotonePlaced _ root le_rfl (fun j hj _ => uf j (by omega))
  obtain ⟨k,v,kt,down,vi,vo,v6,v35,pl,stack,vf⟩ := OwnedRank.checked.1 R B top n h t [] u (by omega) cf nf good
    ((uf 6 (by decide)).trans free) ((uf 35 (by decide)).trans nr) old (by change u.mem 34=0;simp [u,NatState.put])
  simp only [List.append_nil] at stack
  let route := rankRoute h t n
  have ob := ordBound h t n
  obtain ⟨fg,_,linked,ended,eq,cost⟩ := path h t n good cf
  obtain ⟨d,seed,di,do',cut,df⟩ := fringe v route.focus route.rank pl v35 (by dsimp [route];omega) (by omega)
  have heap (j : ℕ) (hj : 128 ≤ j) (_ : j<top+3*h) : d.mem j=v.mem j := df j (by omega) (by omega)
  have st : rankStack B R (top+3*h) d.mem (d.mem 34) route.parents := by rw [df 34 (by decide) (by decide)];exact stackMove _ stack le_rfl heap
  have ⟨g,sz⟩ := seedSound route.rank fg
  change spent (floorLeaves route.rank route.focus) route.parents+1=_ at cost
  obtain ⟨m,w,e,mt,wt,up,ei,eo,e6,result,gs,popn,ef⟩ := upLoop route.parents (top+3*h) 0 route.focus (floorLeaves route.rank route.focus) d bf
    (by omega) (by omega) ((df 6 (by decide) (by decide)).trans v6) linked st g cut sz
  have total : top+3*h+w=top+(3*h+w) := by omega
  change folded (floorLeaves route.rank route.focus) route.parents=_ at eq
  change endNode route.focus route.parents=t at ended
  rw [eq,total] at result
  rw [eq] at gs
  rw [eq,ended] at popn
  refine ⟨_,3*h+w,e,by omega,by omega,.seq init (.seq down (.seq seed up)),ei.trans (di.trans vi),eo.trans (do'.trans vo),e6.trans total,
    result.1,result.2,gs.1,gs.2,popn,?_⟩
  intro j no range
  have nr : j∉rankRegs := by simp [splitRegisters,joinWorkRegs] at no;simp [rankRegs];tauto
  refine (ef j no (by omega)).trans ((df _ ?_ ?_).trans ((vf j nr (by omega)).trans (uf _ ?_)))
  all_goals simp [splitRegisters,joinWorkRegs] at no;tauto


theorem checked : NativeRankSplitSpec ∧ NativeOptionalAppendSpec := by
  refine ⟨splitProof,?_,fun _ _ => optCountCat,callRoom⟩
  intro R B top l r dst a b s al ah bl bh dl dh
  exact catRun (R:=R) (B:=B) (top:=top) l r dst al ah bl bh dl dh a b s

end OwnedSplit
namespace OwnedSplice

open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM


private theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    refine ⟨row.old,row.lower.trans later,?_⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · refine ⟨row.old,row.lower.trans later,?_⟩
      intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
private theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact monotonePlaced _ p le heap
private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (before _ p).2;omega
private theorem copyRoot {R B top} (s : NatState) (src dst : ℕ) (x : Table) (sh : src<64) (dh : dst<64)
    (cap : top<R) (p : optionPlaced B R top s src x) :
    ∃ d : NatState,BEval R (.set dst (reg src)) s 1 d ∧ d.input=s.input ∧ d.output=s.output ∧ optionPlaced B R top d dst x ∧
      ∀j,j≠dst → d.mem j=s.mem j := by
  let d := s.put dst (s.mem src)
  have keep (j : ℕ) (n : j≠dst) : d.mem j=s.mem j := by simp [d,NatState.put,Function.update_of_ne n]
  exact ⟨d,.set ⟨Or.inl sh,optFits x s src p cap⟩,rfl,rfl,optTransport x s d src dst p le_rfl (by simp [d,NatState.put])
    (fun j hj _ => keep j (by omega)),keep⟩

private theorem divideRun {R B top} (r ordinal : ℕ) (_rl : 40≤r) (rh : r<64) (ol : 40≤ordinal) (oh : ordinal<64)
    (x : Table) (n : ℕ) (s : NatState) (bf : B<R) (cap : top+divideWords n x<R) (cf : optCount x<R) (nf : n<R)
    (good : Sound orderOps x) (free : s.mem 6=top) (ord : s.mem ordinal=n) (root : optionPlaced B R top s r x) :
    let cut:=divide orderOps x n
    ∃ (cost words : ℕ) (d : NatState),cost≤divideTicks n x ∧ words≤divideWords n x ∧ BEval R (nativeDivide r ordinal) s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ optionPlaced B R (top+words) d 40 cut.1 ∧
      optionPlaced B R (top+words) d 41 cut.2 ∧ Sound orderOps cut.1 ∧ Sound orderOps cut.2 ∧ optCount cut.1+optCount cut.2=optCount x ∧
      ∀j,j∉splitRegisters → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  have tcap : top<R := by omega
  have cond : (reg r).small R s.mem := ⟨Or.inl rh,optFits x s r root tcap⟩
  have zero : (0 : Expr).small R s.mem := by change 0<R;omega
  cases x with
  | none =>
    change s.mem r=0 at root
    let u:=s.put 40 0
    let d:=u.put 41 0
    have fst : BEval R (.set 40 0) s 1 u := .set zero
    have snd : BEval R (.set 41 0) u 1 d := .set (by change 0<R;omega)
    have f (j : ℕ) (j40 : j≠40) (j41 : j≠41) : d.mem j=s.mem j := by simp [d,u,NatState.put,Function.update_of_ne,j40,j41]
    have act : BEval R (nativeDivide r ordinal) s 3 d := Executes.no (a:=(0 : Expr)) (b:=reg r) (s:=s) ⟨zero,cond⟩
      (by change s.mem r≤0;omega) (.seq fst snd)
    exact ⟨3,0,d,by change 3≤3;decide,by change 0≤0;decide,act,rfl,rfl,(f 6 (by decide) (by decide)).trans free,
      by change d.mem 40=0;simp [d,u,NatState.put],by change d.mem 41=0;simp [d,NatState.put],good,good,rfl,
      fun j nr _ => by simp [splitRegisters] at nr;exact f j (by tauto) (by tauto)⟩
  | some t =>
    have lo := (before _ root).1
    let u:=s.put 38 (s.mem r)
    let v:=u.put 35 n
    have uf (j : ℕ) (ne : j≠38) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne ne]
    have vf (j : ℕ) (j35 : j≠35) (j38 : j≠38) : v.mem j=s.mem j := by simp [v,NatState.put,Function.update_of_ne j35,uf j j38]
    have uord := (uf ordinal (by omega)).trans ord
    have old : placed B R top v.mem (v.mem 38) (encode t) := by
      rw [show v.mem 38=s.mem r by simp [v,u,NatState.put]];exact monotonePlaced _ root le_rfl (fun j hj _ => vf j (by omega) (by omega))
    have fst : BEval R (.set 38 (reg r)) s 1 u := .set cond
    have snd : BEval R (.set 35 (reg ordinal)) u 1 v := by change BEval _ _ _ _ (u.put 35 n);rw [←uord];exact .set ⟨Or.inl oh,by omega⟩
    change top+(3*t.height+123*splitCost orderOps t n)<R at cap
    obtain ⟨c,w,d,ct,wt,splitRun,di,do',d6,l,b,gl,gb,pop,df⟩ := OwnedSplit.checked.1.1 R B top n t.height t v bf
      (by omega) cf nf (good t (by simp)) ((vf 6 (by decide) (by decide)).trans free) (by simp [v,NatState.put]) old
    have act : BEval R (nativeDivide r ordinal) s (1+(1+(1+c))) d := Executes.yes (a:=(0 : Expr)) (b:=reg r) (s:=s) ⟨zero,cond⟩
      (by change 0<s.mem r;omega) (.seq fst (.seq snd splitRun))
    refine ⟨_,w,d,by change _≤14*t.height+187*splitCost orderOps t n+9;omega,wt,act,di,do',d6,l,b,gl,gb,pop,?_⟩
    intro j nr range
    exact (df _ nr range).trans (vf j (by simp [splitRegisters] at nr;tauto) (by simp [splitRegisters] at nr;tauto))

private theorem keepRoot {B R top w j : ℕ} {s d : NatState} {regs : Finset ℕ} (x : Table) (p : optionPlaced B R top s j x)
    (big : 128 ≤ top) (low : j<64) (nr : j∉regs) (small : ∀k,128 ≤ k → k∉regs)
    (frame : ∀k,k∉regs → (k<top ∨ top+w≤k) → d.mem k=s.mem k) : optionPlaced B R (top+w) d j x :=
  optTransport _ _ _ _ _ p (by omega) (frame _ nr (Or.inl (by omega))) (fun k hk lt => frame _ (small _ hk) (Or.inl lt))
private theorem splitLow (j : ℕ) (hj : 128 ≤ j) : j∉splitRegisters := by simp [splitRegisters,joinWorkRegs];omega
private theorem catLow (dst : ℕ) (dh : dst<64) (j : ℕ) (hj : 128 ≤ j) : j∉callRegisters dst := by simp [callRegisters,joinWorkRegs];omega
private theorem programRoom : nativeSplice.room := by
  have divideRoom (r i : ℕ) : (nativeDivide r i).room := by
    exact ⟨⟨by decide,by change 65+1≤128;decide⟩,⟨⟨by decide,by change 64+1≤128;decide⟩,
      ⟨by decide,by change 64+1≤128;decide⟩,OwnedSplit.checked.1.2⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩
  exact ⟨divideRoom 50 52,⟨by decide,by decide⟩,divideRoom 41 53,OwnedSplit.checked.2.2.2 54 51 55 (by decide),
    OwnedSplit.checked.2.2.2 55 41 54 (by decide)⟩

theorem checked : NativePersistentSpliceSpec := by
  refine ⟨?_,programRoom⟩
  intro R B top i n x repl s bf big cap count ix del xg rg free si sn xr rr
  let a:=divide orderOps x i
  let b:=divide orderOps a.2 n
  let both:=cat orderOps a.1 repl
  change top+(divideWords i x+divideWords n a.2+41*joinCost a.1 repl+41*joinCost both b.2)<R at cap
  obtain ⟨k,w,u,kt,wt,one,ui,uo,u6,left,right,lg,rg',pop1,uf⟩ := divideRun 50 52 (by decide) (by decide) (by decide) (by decide) x i s
    bf (by omega) (by omega) ix xg free si xr
  change optCount a.1+optCount a.2=optCount x at pop1
  have repU := keepRoot repl rr big (by decide) (by decide : 51∉splitRegisters) splitLow uf
  obtain ⟨v,save,vi,vo,leftV,vf⟩ := copyRoot u 40 54 a.1 (by decide) (by decide) (by omega) left
  have rightV := optTransport a.2 u v 41 41 right le_rfl (vf 41 (by decide)) (fun j hj _ => vf j (by omega))
  have repV := optTransport repl u v 51 51 repU le_rfl (vf 51 (by decide)) (fun j hj _ => vf j (by omega))
  have v53 := (vf 53 (by decide)).trans ((uf 53 (by decide) (Or.inl (by omega))).trans sn)
  obtain ⟨m,z,f,mt,zt,two,fi,fo,f6,_,suffix,_,sg,pop2,ff⟩ := divideRun 41 53 (by decide) (by decide) (by decide) (by decide)
    a.2 n v bf (by omega) (by omega) del rg' ((vf 6 (by decide)).trans u6) v53 rightV
  change optCount b.1+optCount b.2=optCount a.2 at pop2
  have leftF := keepRoot a.1 leftV (by omega) (by decide) (by decide : 54∉splitRegisters) splitLow ff
  have repF := keepRoot repl repV (by omega) (by decide) (by decide : 51∉splitRegisters) splitLow ff
  obtain ⟨m1,w1,d,mt1,wt1,cat1,di,do',d6,dRoot,dg,df⟩ := OwnedSplit.checked.2.1 R B (top+w+z) 54 51 55 a.1 repl f
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) bf (by omega) (by omega) (by omega) lg rg f6 leftF repF
  have bothCount : optCount both=optCount a.1+optCount repl := OwnedSplit.checked.2.2.1 _ _ lg rg
  have suf := keepRoot b.2 suffix (by omega) (by decide) (by decide : 41∉callRegisters 55) (catLow 55 (by decide)) df
  obtain ⟨m2,w2,e,mt2,wt2,cat2,ei,eo,e6,endRoot,eg,ef⟩ := OwnedSplit.checked.2.1 R B (top+w+z+w1) 55 41 54 both b.2 d
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) bf (by omega) (by omega) (by omega) dg sg d6 dRoot suf
  have outCount := OwnedSplit.checked.2.2.1 both b.2 dg sg
  have total : top+w+z+w1+w2=top+(w+z+w1+w2) := by omega
  refine ⟨_,w+z+w1+w2,e,?_,?_,.seq one (.seq save (.seq two (.seq cat1 cat2))),ei.trans (di.trans (fi.trans (vi.trans ui))),
    eo.trans (do'.trans (fo.trans (vo.trans uo))),e6.trans total,?_,eg,?_,?_⟩
  · change _≤divideTicks i x+1+divideTicks n a.2+60*joinCost a.1 repl+60*joinCost both b.2;omega
  · change _≤divideWords i x+divideWords n a.2+41*joinCost a.1 repl+41*joinCost both b.2;omega
  · rwa [total] at endRoot
  · change optCount (cat orderOps both b.2)≤optCount x+optCount repl;omega
  · intro j nr range
    simp only [spliceRegisters,Finset.mem_insert,not_or] at nr
    have g54 : j∉callRegisters 54 := by simp [splitRegisters,joinWorkRegs] at nr;simp [callRegisters,joinWorkRegs];tauto
    have g55 : j∉callRegisters 55 := by simp [splitRegisters,joinWorkRegs] at nr;simp [callRegisters,joinWorkRegs];tauto
    exact (ef j g54 (by omega)).trans ((df _ g55 (by omega)).trans ((ff _ nr.2.2 (by omega)).trans ((vf _ nr.1).trans (uf _ nr.2.2 (by omega)))))


end OwnedSplice
open SignatureProvenance

private theorem root_tip_or_branch {m : ℕ→ℕ} (p : ℕ) (t : Bin) : p∈roots m p t := by
  cases t <;> simp [roots]

private theorem strengthen {B R top m p} (t : Bin) (bound : O.cut≤top)
    (ok : SignatureArena.placed B R top m p t)
    (fromOld : ∀j,j∈roots m p t → j<O.cut → j∈O.allowed) : placed B R top m p t := by
  induction t generalizing p with
  | tip k n =>
    obtain ⟨low,high,row,id⟩:=ok
    exact ⟨low,high,⟨fromOld _ (root_tip_or_branch _ _),bound,row⟩,id⟩
  | fork deg a b ia ib =>
    obtain ⟨low,high,row,left,right⟩:=ok
    refine ⟨low,high,⟨fromOld _ (root_tip_or_branch _ _),bound,row⟩,ia left ?_,ib right ?_⟩
    · intro j hj
      exact fromOld j (Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl hj)))
    · intro j hj
      exact fromOld j (Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr hj)))

private theorem forget {B R top m p} (t : Bin) (ok : placed B R top m p t) :
    SignatureArena.placed B R top m p t ∧ (∀j,j∈roots m p t → j<O.cut → j∈O.allowed) := by
  induction t generalizing p with
  | tip k n =>
    obtain ⟨low,high,row,id⟩:=ok
    refine ⟨⟨low,high,row.atWord,id⟩,?_⟩
    intro j hj
    obtain rfl : j=p := Finset.mem_singleton.mp hj
    exact row.old
  | fork deg a b ia ib =>
    obtain ⟨low,high,row,left,right⟩:=ok
    obtain ⟨ha,ma⟩:=ia left
    obtain ⟨hb,mb⟩:=ib right
    refine ⟨⟨low,high,row.atWord,ha,hb⟩,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | child
    · exact row.old
    · rcases Finset.mem_union.mp child with a | b
      · exact ma _ a
      · exact mb _ b

private theorem strengthenOpt {B R top} (s : NatState) (r : ℕ) (x : Table) (low : O.cut≤top)
    (ok : SignatureArena.optionPlaced B R top s r x)
    (old : ∀j,j∈optional s r x → j<O.cut → j∈O.allowed) : optionPlaced B R top s r x := by
  cases x with
  | none => exact ok
  | some a => exact strengthen _ low ok old

private theorem forgetOpt {B R top} (s : NatState) (r : ℕ) (x : Table) (ok : optionPlaced B R top s r x) :
    SignatureArena.optionPlaced B R top s r x ∧ (∀j,j∈optional s r x → j<O.cut → j∈O.allowed) := by
  cases x with
  | none => exact ⟨ok,fun _ hj => False.elim ((Finset.notMem_empty _) hj)⟩
  | some a => exact forget _ ok
omit O in
theorem checked : NativeSpliceProvenanceSpec := by
  intro R B top i n x repl s hB topLo room count iR nR okx okr reg6 reg52 reg53 px pr
  let : Origin := ⟨top,optional s 50 x ∪ optional s 51 repl⟩
  have mx := strengthenOpt s 50 x (show Origin.cut≤top from le_rfl) px
    (fun j hj _ => Finset.mem_union.mpr (Or.inl hj))
  have mr := strengthenOpt s 51 repl (show Origin.cut≤top from le_rfl) pr
    (fun j hj _ => Finset.mem_union.mpr (Or.inr hj))
  obtain ⟨cost,words,d,tc,wc,run,inp,out,cursor,tree,_,_,frame⟩ :=
    OwnedSplice.checked.1 R B top i n x repl s hB topLo room count iR nR okx okr reg6 reg52 reg53 mx mr
  obtain ⟨physical,origin⟩ := forgetOpt d 54 _ tree
  exact ⟨cost,words,d,tc,wc,run,inp,out,cursor,physical,origin,frame⟩

end DynApproxIdx.Main.SignatureOriginProof

open DynApproxIdx.Main.SignatureProvenance

theorem solution : NativeSpliceProvenanceSpec := by
  exact DynApproxIdx.Main.SignatureOriginProof.checked

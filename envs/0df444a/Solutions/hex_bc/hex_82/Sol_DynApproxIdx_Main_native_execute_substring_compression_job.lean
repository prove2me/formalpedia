-- Prove2me | solution 1 for DynApproxIdx.Main.native_execute_substring_compression_job
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:42:33.477215+00:00
-- url     : https://prove2.me/submissions/f098b46b-e27a-44d3-b067-a00804aacad7

import Definitions.hex_f5.hex_05.Def_DynApproxIdx_Main_NativeSubstringArmExecution
import Theorems.hex_ce.hex_74.Thm_DynApproxIdx_Main_native_compress_substring_fringes
open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeInternedParsePass RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence NativeOrderedLookup
open RangeTree.RAM.Expr (reg)

namespace InvocationArena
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
end InvocationArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact InvocationArena.monotonePlaced _ p le heap
private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (InvocationArena.before _ p).2;omega
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)


open NativeSubstringPassInput NativeSubstringCompression NativeSubstringLayerSplit NativeSubstringArmExecution NativeFragmentEndpoint NativeFragmentSplit
private def Frozen (s d : NatState) := ∀i,62 ≤ i → d.mem i=s.mem i
private abbrev Assigns := List (ℕ×Expr×ℕ)
private def vals (a : Assigns) (s : NatState) : NatState := a.foldl (fun u x=>u.put x.1 x.2.2) s
private def ops (a : Assigns) := NativeFragmentSplit.assigns (a.map (fun x=>(x.1,x.2.1)))
private def Allowed (R : ℕ) (s : NatState) (a : Assigns) := ∀x∈a,x.1<62 ∧ ∀d:NatState,Frozen s d →
  x.2.1.small R d.mem ∧ x.2.1.eval d.mem=x.2.2
private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private theorem evalPlan {R s} (a : Assigns) (ok : Allowed R s a) (d : NatState) (same : Frozen s d) :
    BEval R (ops a) d a.length (vals a d) := by
  induction a generalizing d with
  | nil => exact .skip _
  | cons h t ih =>
    have ⟨tiny,valid⟩:=ok h (by simp)
    have ⟨v,e⟩:=valid d same
    have put : BEval R (.set h.1 h.2.1) d 1 (d.put h.1 h.2.2) := e ▸ Executes.set v
    have tail:=ih (fun x inc=>ok x (List.mem_cons_of_mem _ inc)) (d.put h.1 h.2.2) (fun i hi=>(putEq _ _ _ _ (by omega)).trans (same i hi))
    obtain ⟨r,expr,n⟩:=h
    change BEval _ (.seq (.set r expr) (ops t)) d (t.length+1) (vals t (d.put r n))
    rw [Nat.add_comm t.length 1];exact .seq put tail
private theorem valuesKeep (a : Assigns) (s : NatState) : (vals a s).input=s.input ∧ (vals a s).output=s.output ∧
    ∀i,(∀x∈a,x.1≠i) → (vals a s).mem i=s.mem i := by
  induction a generalizing s with
  | nil => exact ⟨rfl,rfl,fun _ _=>rfl⟩
  | cons h t ih =>
    have ⟨ip,ot,keep⟩:=ih (s.put h.1 h.2.2)
    exact ⟨ip,ot,fun i hi=>(keep _ (fun x hx=>hi _ (List.mem_cons_of_mem _ hx))).trans (putEq _ _ _ _ (hi _ (by simp)).symm)⟩
private theorem loaded (a : Assigns) (s : NatState) (uniq : (a.map Prod.fst).Nodup) {x} (mem : x∈a) : (vals a s).mem x.1=x.2.2 := by
  induction a generalizing s with
  | nil => cases mem
  | cons h t ih =>
    have ⟨absent,uniq'⟩:=List.nodup_cons.mp uniq
    rcases List.mem_cons.mp mem with rfl|inT
    · have h:= (valuesKeep t (s.put x.1 x.2.2)).2.2 x.1 (fun z hz eq=>absent (List.mem_map.mpr ⟨z,hz,eq⟩))
      exact h.trans (by simp [NatState.put])
    · exact ih (s.put h.1 h.2.2) uniq' inT
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R x : ℕ} (s : NatState) (fit : x<R) : V R s (.lit x) x := ⟨fit,rfl⟩
private theorem cellV {R r p : ℕ} (xs : List ℕ) (s d : NatState) (base : s.mem r=p) (big : 128 ≤ p)
    (tiny : r<64) (high : 62≤r) (cap : p+xs.length<R) (words : wordsAt s.mem p xs) (fits : ∀v∈xs,v<R) (keep : Frozen s d)
    (i : ℕ) (ok : i<xs.length) : V R d (cell r i) xs[i]! := by
  have ptr := (keep r high).trans base
  have val := (keep (p+i) (by omega)).trans (words i ok)
  have f : xs[i]!<R := fits _ (by rw [getElem!_pos xs i ok];exact List.getElem_mem ok)
  have read : (cell r i).eval d.mem=xs[i]! := by simpa [cell,pointer,Expr.eval,Op.nat,ptr] using val
  refine ⟨?_,read⟩
  exact ⟨⟨⟨Or.inl tiny,ptr.trans_lt (by omega)⟩,by change i<R;omega⟩,Or.inr (by change 128 ≤ d.mem r+i;omega),read.trans_lt f⟩
private theorem vadd {R x y : ℕ} {a b : Expr} {s : NatState} (v : V R s a x) (t : V R s b y) : V R s (a+b) (x+y) :=
  ⟨⟨v.1,t.1⟩,congrArg₂ Nat.add v.2 t.2⟩
private theorem vmul {R x y : ℕ} {a b : Expr} {s : NatState} (v : V R s a x) (t : V R s b y) : V R s (a*b) (x*y) :=
  ⟨⟨v.1,t.1⟩,congrArg₂ Nat.mul v.2 t.2⟩

private def startup (a : Invocation) (root : ℕ) : Assigns :=
  let arm:=a.arm.words a.name
  let h:=beforeWords a.job root
  [(30,cell 62 0,arm[0]!),(29,cell 62 0+6*cell 62 1,arm[0]!+6*arm[1]!),
   (33,cell 62 2,arm[2]!),(32,cell 62 2+6*cell 62 3,arm[2]!+6*arm[3]!),
   (52,cell 62 4,arm[4]!),(51,cell 62 5,arm[5]!),(56,cell 62 6,arm[6]!),(55,cell 62 7,arm[7]!),
   (47,cell 63 0,h[0]!),(46,cell 63 1,h[1]!),(1,cell 63 2,h[2]!),(6,cell 63 3,h[3]!),(50,cell 63 4,h[4]!),
   (35,cell 63 5,h[5]!),(58,cell 63 5,h[5]!),(59,cell 63 6,h[6]!),(60,cell 63 6,h[6]!)]
private theorem loadIt {R s} (a : Invocation) (root : ℕ) (inst : s.mem 62=a.instruction) (hdr : s.mem 63=a.header)
    (ib : 128 ≤ a.instruction) (il : a.instruction+8<R) (hb : 128 ≤ a.header) (hl : a.header+7<R)
    (iw : wordsAt s.mem a.instruction (a.arm.words a.name)) (hw : wordsAt s.mem a.header (beforeWords a.job root))
    (ifit : ∀v∈a.arm.words a.name,v<R) (hff : ∀v∈beforeWords a.job root,v<R) :
    let u:=vals (startup a root) s
    BEval R loadArm s 17 u ∧ u.input=s.input ∧ u.output=s.output ∧
    (∀i,i∉(loaderPairs.map Prod.fst).toFinset → u.mem i=s.mem i) ∧ ∀x∈startup a root,u.mem x.1=x.2.2 := by
  intro u
  have ok : Allowed R s (startup a root) := by
    intro x h
    simp only [startup,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals refine ⟨by dsimp only;decide,?_⟩; intro d agree
    · exact cellV _ s d inst ib (by decide) (by decide) il iw ifit agree 0 (by change 0<8;decide)
    · exact vadd (cellV _ s d inst ib (by decide) (by decide) il iw ifit agree 0 (by change 0<8;decide)) (vmul (litV d (by change 6<R;omega)) (cellV _ s d inst ib (by decide) (by decide) il iw ifit agree 1 (by change 1<8;decide)))
    · exact cellV _ s d inst ib (by decide) (by decide) il iw ifit agree 2 (by change 2<8;decide)
    · exact vadd (cellV _ s d inst ib (by decide) (by decide) il iw ifit agree 2 (by change 2<8;decide)) (vmul (litV d (by change 6<R;omega)) (cellV _ s d inst ib (by decide) (by decide) il iw ifit agree 3 (by change 3<8;decide)))
    · exact cellV _ s d inst ib (by decide) (by decide) il iw ifit agree 4 (by change 4<8;decide)
    · exact cellV _ s d inst ib (by decide) (by decide) il iw ifit agree 5 (by change 5<8;decide)
    · exact cellV _ s d inst ib (by decide) (by decide) il iw ifit agree 6 (by change 6<8;decide)
    · exact cellV _ s d inst ib (by decide) (by decide) il iw ifit agree 7 (by change 7<8;decide)
    · exact cellV _ s d hdr hb (by decide) (by decide) hl hw hff agree 0 (by change 0<7;decide)
    · exact cellV _ s d hdr hb (by decide) (by decide) hl hw hff agree 1 (by change 1<7;decide)
    · exact cellV _ s d hdr hb (by decide) (by decide) hl hw hff agree 2 (by change 2<7;decide)
    · exact cellV _ s d hdr hb (by decide) (by decide) hl hw hff agree 3 (by change 3<7;decide)
    · exact cellV _ s d hdr hb (by decide) (by decide) hl hw hff agree 4 (by change 4<7;decide)
    · exact cellV _ s d hdr hb (by decide) (by decide) hl hw hff agree 5 (by change 5<7;decide)
    · exact cellV _ s d hdr hb (by decide) (by decide) hl hw hff agree 5 (by change 5<7;decide)
    · exact cellV _ s d hdr hb (by decide) (by decide) hl hw hff agree 6 (by change 6<7;decide)
    · exact cellV _ s d hdr hb (by decide) (by decide) hl hw hff agree 6 (by change 6<7;decide)
  have f:=valuesKeep (startup a root) s
  refine ⟨evalPlan _ ok _ (fun _ _=>rfl),f.1,f.2.1,?_,fun x hx=>loaded _ _ (by change ([30,29,33,32,52,51,56,55,47,46,1,6,50,35,58,59,60]:List ℕ).Nodup;decide) hx⟩
  intro i nr;apply f.2.2 i
  intro x inc eq
  have m : i∈(startup a root).map Prod.fst := List.mem_map.mpr ⟨x,inc,eq⟩
  apply nr;apply List.mem_toFinset.mpr;exact m
private theorem regVal {R i v : ℕ} (s : NatState) (tiny : i<64) (eq : s.mem i=v) (fit : v<R) : V R s (reg i) v :=
  ⟨⟨Or.inl tiny,eq.trans_lt fit⟩,eq⟩
private theorem storeVal {R ptr off x v : ℕ} (s : NatState) {e : Expr} (whereAt : s.mem 63=ptr) (low : 128 ≤ ptr) (cap : ptr+off<R)
    (value : V R s e v) (addr : x=ptr+off) : BEval R (.store (pointer 63 off) e) s 1 (s.put x v) := by
  have act : BEval R (.store (pointer 63 off) e) s 1 _ :=
    .store ⟨⟨Or.inl (by decide),by omega⟩,by change off<R;omega⟩ (Or.inr (by change 128 ≤ s.mem 63+off;omega)) value.1
  have eq : (pointer 63 off).eval s.mem=x := by simp [pointer,Expr.eval,Op.nat,whereAt,addr]
  rw [←eq,←value.2];exact act
private theorem saveIt {R header top root last start m} (s : NatState) (low : 128 ≤ header) (hc : header+9<R)
    (tc : top<R) (rc : root<R) (end' : last<R) (size : start+6*m=last)
    (r63 : s.mem 63=header) (r6 : s.mem 6=top) (r50 : s.mem 50=root) (r59 : s.mem 59=last) (r61 : s.mem 61=start) :
    ∃ d : NatState,BEval R saveArm s 4 d ∧ d.mem (header+3)=top ∧ d.mem (header+4)=root ∧ d.mem (header+7)=start ∧ d.mem (header+8)=m ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀i,i≠header+3 → i≠header+4 → i≠header+7 → i≠header+8 → d.mem i=s.mem i := by
  let a:=s.put (header+3) top
  let b:=a.put (header+4) root
  let c:=b.put (header+7) start
  let d:=c.put (header+8) m
  have fa {i} (h : i≠header+3) : a.mem i=s.mem i := putEq _ _ _ _ h
  have fb {i} (h : i≠header+4) : b.mem i=a.mem i := putEq _ _ _ _ h
  have fc {i} (h : i≠header+7) : c.mem i=b.mem i := putEq _ _ _ _ h
  have fd {i} (h : i≠header+8) : d.mem i=c.mem i := putEq _ _ _ _ h
  have ar (i : ℕ) (h : i<64) := fa (show i≠header+3 by omega)
  have br (i : ℕ) (h : i<64) := (fb (show i≠header+4 by omega)).trans (ar i h)
  have cr (i : ℕ) (h : i<64) := (fc (show i≠header+7 by omega)).trans (br i h)
  have first:=storeVal (off:=3) s r63 low (by omega) (regVal s (by decide : 6<64) r6 tc) rfl
  have second:=storeVal (off:=4) a ((ar 63 (by decide)).trans r63) low (by omega) (regVal a (by decide : 50<64) ((ar 50 (by decide)).trans r50) rc) rfl
  have third:=storeVal (off:=7) b ((br 63 (by decide)).trans r63) low (by omega) (regVal b (by decide : 61<64) ((br 61 (by decide)).trans r61) (by omega : start<R)) rfl
  have st:=regVal c (by decide : 61<64) ((cr 61 (by decide)).trans r61) (by omega : start<R)
  have en:=regVal c (by decide : 59<64) ((cr 59 (by decide)).trans r59) end'
  have nr : V R c ((reg 59-reg 61)/6) m := by
    refine ⟨⟨⟨en.1,st.1⟩,(litV c (by omega : 6<R)).1⟩,?_⟩
    change (c.mem 59-c.mem 61)/6=m
    rw [(cr 59 (by decide)).trans r59,(cr 61 (by decide)).trans r61,←size,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0<6)]
  have fourth:=storeVal (off:=8) c ((cr 63 (by decide)).trans r63) low (by omega) nr rfl
  refine ⟨d,.seq first (.seq second (.seq third fourth)),?_,?_,?_,?_,rfl,rfl,fun i h1 h2 h3 h4=>(fd h4).trans ((fc h3).trans ((fb h2).trans (fa h1)))⟩
  · rw [fd (by omega),fc (by omega),fb (by omega)];simp [a,NatState.put]
  · rw [fd (by omega),fc (by omega)];simp [b,NatState.put]
  · rw [fd (by omega)];simp [c,NatState.put]
  · simp [d,NatState.put]

open NativeWeightedRunFormation
private theorem rows_repeat (x n : ℕ) (xs : List ℕ) :
    rows (List.replicate (n+1) x ++ xs) =
      match rows xs with
      | [] => [(x,n+1)]
      | (y,k)::ys => if x=y then (x,k+(n+1))::ys else (x,n+1)::(y,k)::ys := by
  induction n with
  | zero =>
    simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,rows];rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,rows,ih]
    cases prev : rows xs with
    | nil => simp
    | cons h tail =>
      obtain ⟨y,k⟩:=h
      by_cases eq : x=y <;> simp [eq,Nat.add_assoc]

private theorem diffLen (x : NativeWeightedRunFormation.Block) (bs : List NativeWeightedRunFormation.Block) (positive : 0<x.2) :
    (runItems (expand bs)).length≤(runItems (expand (x::bs))).length ∧
    (runItems (expand (x::bs))).length≤(runItems (expand bs)).length+1 := by
  obtain ⟨id,m⟩ := x
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by exact Nat.ne_of_gt positive)
  simp only [runItems,List.length_map]
  change (rows (expand bs)).length ≤ (rows (List.replicate (n+1) id ++ expand bs)).length ∧ (rows (List.replicate (n+1) id ++ expand bs)).length ≤ (rows (expand bs)).length+1
  rw [rows_repeat]
  cases prev : rows (expand bs) with
  | nil => simp
  | cons h more =>
    obtain ⟨y,k⟩:=h
    by_cases eq : id=y <;> simp [eq]


private theorem lengthBound (bs : List NativeWeightedRunFormation.Block) (pos : ∀ b∈bs,0<b.2) : (runItems (expand bs)).length≤bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have le := (diffLen b bs (pos b (by simp))).2
    have := ih (fun z hz => pos z (by simp [hz]))
    simp only [List.length_cons];omega

private theorem half_length (side : ℕ → Bool) (ids : List ℕ) : (halfItems side ids).length ≤ ids.length := by
  induction ids using halfItems.induct side with
  | case1 => rfl
  | case2 x => rfl
  | case3 i j rest hit ih => rw [halfItems,if_pos hit];simp only [List.length_cons];omega
  | case4 i j rest fail ih => rw [halfItems,if_neg fail];simp only [List.length_cons] at *;omega
private theorem rowCount (j : Job) (positive : ∀p∈j.plan.items,0<p.2) : j.rows.length≤j.n := by
  obtain ⟨g,mode,B,top,last,w,side,t⟩:=j
  cases mode with
  | runs => exact lengthBound g.items positive
  | pairs => simpa only [Job.rows,Job.n,Job.ids,items,NativeSubstringCompression.text,List.length_map] using half_length side (g.items.map Prod.fst)

private theorem handlesSame (xs : List ℕ) {s d : NatState} {p} (lo : 128 ≤ p) (old : Handles s.mem p xs)
    (keep : ∀j,128 ≤ j → d.mem j=s.mem j) : Handles d.mem p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih => exact ⟨(keep _ (by omega)).trans old.1,ih (by omega) old.2⟩
private theorem edgeRegs (L : List ParseSymbol) (name : ParseSymbol→ℕ) (s : NatState) {ir nr} (p : EndRow) (z : Option FragmentRow)
    (rel : relates L p z) (eq : p=packet name z) (id : s.mem ir=(nameWord name z).1) (n : s.mem nr=(nameWord name z).2) : EndRegs s ir nr p := by
  subst p
  cases z with
  | none => exact n
  | some row => obtain ⟨x,m⟩:=row;exact ⟨id,n,rel.2.2⟩
private theorem namedLen (w : ℕ→ℕ) (t : Table) (rs : List Item) : (named w t rs).length=6*rs.length := by
  induction rs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    let p:=NumericParsePass.put t x
    change (filled w x p.1++named w p.2 xs).length=6*(xs.length+1)
    have len : (filled w x p.1).length=6 := by cases x with | keep=>rfl | make k=>cases k <;>rfl
    rw [List.length_append,len,ih];omega

theorem solution : NativeSubstringArmExecution.Spec := by
  refine ⟨?_,?_⟩
  · intro R a s ready
    let j:=a.job
    let g:=j.plan
    let arm:=a.arm
    obtain ⟨good,safe,bf,big,cnt,small,raw,ncap,low,headerLow,headerHigh,instLow,instHigh,sep,heap,scratch,cap,
      inst,hdr,iw,⟨root,hw,atRoot⟩,lp,rp,la,rb,lr,rr,le,re,lh,rh,plane,model,widths,bits,ifit⟩:=ready
    change g.good R j.w at good
    have topLow : 128 ≤ j.top := low
    change j.top+wordCharge j.N*j.n<g.dst at heap
    change g.dst+9*j.n≤j.last at scratch
    change j.last<R at cap
    change j.last≤a.header at headerLow
    change j.last≤a.instruction at instLow
    have topFit : j.top<R := by omega
    have dstFit : g.dst<R := by omega
    have hLow : 128 ≤ a.header := by omega
    have iLow : 128 ≤ a.instruction := by omega
    have rootSize : root<R := by
      have ok := optFits j.t _ 50 atRoot (by omega : j.top<R)
      simpa [NatState.put] using ok
    have wl := good.2.1
    have sl := good.2.2.2.1
    have wf : g.widthBase<R := by omega
    have sf : g.sideBase<R := by omega
    have headfit : ∀v∈beforeWords j root,v<R := by
      intro v h;simp only [beforeWords,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | change j.plan.widthBase<R;exact wf | change j.plan.sideBase<R;exact sf | change j.plan.dst<R;omega | omega
    let u:=vals (startup a root) s
    obtain ⟨aload,ui,uo,fr,valsAt⟩:=loadIt a root inst hdr iLow instHigh hLow (by omega) iw hw ifit headfit
    have commit (i : ℕ) (hi : i<17) := valsAt ((startup a root)[i]'(show i<(startup a root).length from hi)) (List.getElem_mem ..)
    have clean (i : ℕ) (hi : 128 ≤ i) : u.mem i=s.mem i := fr i (by simp [loaderPairs];omega)
    have leftLen := List.Forall₂.length_eq la
    have rightLen := List.Forall₂.length_eq rb
    have start30 : u.mem 30=g.leftBase := (commit 0 (by decide)).trans lp.symm
    have end29 : u.mem 29=g.leftBase+6*g.leftIds.length := by rw [lp,leftLen];exact commit 1 (by decide)
    have start33 : u.mem 33=g.rightBase := (commit 2 (by decide)).trans rp.symm
    have end32 : u.mem 32=g.rightBase+6*g.rightIds.length := by rw [rp,rightLen];exact commit 3 (by decide)
    have leftReady := edgeRegs a.vocab a.name u g.leftEnd arm.l lr le (ir:=52) (nr:=51) (commit 4 (by decide)) (commit 5 (by decide))
    have rightReady := edgeRegs a.vocab a.name u g.rightEnd arm.r rr re (ir:=56) (nr:=55) (commit 6 (by decide)) (commit 7 (by decide))
    have planeReady (b : Packet) (hb : b∈g.items) := And.intro ((clean (g.widthBase+b.1) (by have :=good.1;omega)).trans (plane b hb).1)
        ((clean (g.sideBase+b.1) (by have :=good.2.2.1;omega)).trans (plane b hb).2)
    have u50 : u.mem 50=root := commit 12 (by decide)
    have oldU:=optTransport _ (s.put 50 root) u 50 50 atRoot le_rfl (by simpa [NatState.put] using u50)
      (fun i hi _=>(clean i hi).trans (putEq s 50 root i (by omega)).symm)
    have setup : j.before R u := ⟨good,⟨commit 8 (by decide),commit 9 (by decide),start30,end29,start33,end32,commit 13 (by decide),
      handlesSame _ good.2.2.2.2.1 lh clean,handlesSame _ good.2.2.2.2.2.2.1 rh clean,leftReady,rightReady,planeReady⟩,safe,bf,big,cnt,small,raw,ncap,low,heap,scratch,cap,
      commit 10 (by decide),commit 11 (by decide),commit 14 (by decide),commit 15 (by decide),commit 16 (by decide),oldU⟩
    obtain ⟨k,words,z,kt,wt,act,zi,zo,after,_,frame⟩:=native_compress_substring_fringes.1.1 R j u setup model.1
    have ⟨z6,z59,z61,tree,buffer⟩:=after
    change z.mem 61+6*j.rows.length=j.last at z61
    have nr := rowCount j (fun b hb=>(small b hb).1)
    change z.mem 6=j.top+words at z6
    change z.mem 59=j.last at z59
    change wordsAt z.mem (z.mem 61) (named j.w j.t j.rows) at buffer
    have topSafe : j.top+words<g.dst := by omega
    have above : 128 ≤ z.mem 61 := by omega
    have z63 : z.mem 63=a.header := (frame 63 (by decide) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by change 63<g.dst;omega))).trans ((fr 63 (by decide)).trans hdr)
    have ze : z.mem 50<R := optFits _ z _ tree (by omega : j.top+words<R)
    obtain ⟨d,save,d3,d4,d7,d8,di,do',df⟩:=saveIt z hLow headerHigh (by omega : j.top+words<R) ze cap z61 z63 z6 rfl z59 rfl
    have dr (r : ℕ) (tiny : r<64) := df r (by omega) (by omega) (by omega) (by omega)
    have dt:=optTransport _ z d 50 50 tree le_rfl (dr 50 (by decide)) (fun i _ high=>df i (by omega) (by omega) (by omega) (by omega))
    have newBuf:=arrChange buffer (m':=d.mem) (fun i lo hi=>by rw [namedLen] at hi;exact df i (by omega) (by omega) (by omega) (by omega))
    obtain ⟨L',pre,model',named',lim,spans'⟩:=native_compress_substring_fringes.2.1 j a.vocab arm.left arm.right arm.l arm.r a.partition model la rb lr rr widths bits
    refine ⟨_,words,d,L',by change 17+(k+4)≤budget j.N j.n+21;omega,wt,.seq aload (.seq act save),?_,di.trans (zi.trans ui),do'.trans (zo.trans uo),?_⟩
    · refine ⟨pre,model',named',lim,spans',d3, d4.trans (dr 50 (by decide)).symm,d7.trans (dr 61 (by decide)).symm,d8,?_,?_,dt⟩
      · change d.mem 61+6*j.rows.length=j.last;rw [dr 61 (by decide)];exact z61
      · rw [dr 61 (by decide)];exact newBuf
    · intro i nr ar outs inp n3 n4 n7 n8
      have ⟨nLoad,nUse⟩ : i∉(loaderPairs.map Prod.fst).toFinset ∧ i∉used := Finset.notMem_union.mp nr
      rw [dr 61 (by decide)] at outs
      exact (df i n3 n4 n7 n8).trans ((frame i nUse ar outs inp).trans (fr i nLoad))
  · intro mode
    refine ⟨?_,(native_compress_substring_fringes.1.2 mode),?_⟩
    · dsimp [loadArm,loaderPairs,NativeFragmentSplit.assigns,cell,pointer,Cmd.room,Expr.need];repeat' apply And.intro;all_goals decide
    · dsimp [saveArm,pointer,Cmd.room,Expr.need];repeat' apply And.intro;all_goals decide

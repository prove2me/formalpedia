-- Prove2me | solution 1 for DynApproxIdx.Main.native_execute_both_substring_fringes
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:44:03.605471+00:00
-- url     : https://prove2.me/submissions/9a7f631d-a6d8-4de5-b31d-751aa5648853

import Definitions.hex_b7.hex_cb.Def_DynApproxIdx_Main_NativeSubstringJobPair
import Theorems.hex_f2.hex_14.Thm_DynApproxIdx_Main_ordered_signature_name_interning
import Theorems.hex_bc.hex_82.Thm_DynApproxIdx_Main_native_execute_substring_compression_job
import Theorems.hex_ce.hex_74.Thm_DynApproxIdx_Main_native_compress_substring_fringes
open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeInternedParsePass RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence NativeOrderedLookup
open RangeTree.RAM.Expr (reg)

namespace BatchArena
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
end BatchArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact BatchArena.monotonePlaced _ p le heap
private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (BatchArena.before _ p).2;omega
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)


open NativeSubstringPassInput NativeSubstringCompression NativeSubstringLayerSplit NativeSubstringArmExecution NativeFragmentEndpoint NativeFragmentSplit

open NativeSubstringJobPair NativeWeightedRunFormation
private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R x : ℕ} (s : NatState) (fit : x<R) : V R s (.lit x) x := ⟨fit,rfl⟩
private theorem regVal {R i v : ℕ} (s : NatState) (tiny : i<64) (eq : s.mem i=v) (fit : v<R) : V R s (reg i) v :=
  ⟨⟨Or.inl tiny,eq.trans_lt fit⟩,eq⟩
private theorem storeVal {R ptr off x v : ℕ} (s : NatState) {e : Expr} (whereAt : s.mem 63=ptr) (low : 128 ≤ ptr) (cap : ptr+off<R)
    (value : V R s e v) (addr : x=ptr+off) : BEval R (.store (pointer 63 off) e) s 1 (s.put x v) := by
  have act : BEval R (.store (pointer 63 off) e) s 1 _ :=
    .store ⟨⟨Or.inl (by decide),by omega⟩,by change off<R;omega⟩ (Or.inr (by change 128 ≤ s.mem 63+off;omega)) value.1
  have eq : (pointer 63 off).eval s.mem=x := by simp [pointer,Expr.eval,Op.nat,whereAt,addr]
  rw [←eq,←value.2];exact act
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
private theorem namedLen (w : ℕ→ℕ) (t : Table) (rs : List Item) : (named w t rs).length=6*rs.length := by
  induction rs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    let p:=NumericParsePass.put t x
    change (filled w x p.1++named w p.2 xs).length=6*(xs.length+1)
    have len : (filled w x p.1).length=6 := by cases x with | keep=>rfl | make k=>cases k <;>rfl
    rw [List.length_append,len,ih];omega

private theorem charges {n m} (h : n ≤ m) : wordCharge n≤wordCharge m ∧ stepCharge n ≤ stepCharge m := by
  have lg : logBound n≤logBound m := Nat.add_le_add_right (Nat.log_mono_right (show n+2 ≤ m+2 by omega) : Nat.log 2 (n+2)≤_) 1
  have sq:=Nat.pow_le_pow_left lg 2;unfold wordCharge stepCharge;omega

private theorem packCount (rs : List Item) (t : Table) (good : valid t) : count (pack t rs).2≤count t+rs.length := by
  induction rs generalizing t with
  | nil => simp [pack]
  | cons a rs ih =>
    cases a with
    | keep i =>
      have := ih t good
      change count (pack t rs).2 ≤ _;simp only [List.length_cons];omega
    | make k =>
      obtain ⟨valid',_,_,_,pop,_⟩:=ordered_signature_name_interning t k good
      have := ih (intern t k).2 valid'
      change count (pack (intern t k).2 rs).2 ≤ _;simp only [List.length_cons];omega
private theorem keepGet {L L' : List ParseSymbol} (pre : L <+: L') (i : ℕ) (h : i<L.length) : L'[i]?=L[i]? := by
  obtain ⟨suffix,rfl⟩:=pre
  exact List.getElem?_append_left h
private theorem preserveSpells {L L' : List ParseSymbol} (pre : L <+: L') {ids ws} (h : spells L ids ws) : spells L' ids ws := by
  apply h.imp
  intro i x eq
  rw [keepGet pre i (List.getElem?_eq_some_iff.mp eq).1,eq]
private theorem preserveEnd {L L' : List ParseSymbol} (pre : L <+: L') {p z} (h : relates L p z) : relates L' p z := by
  cases p <;> cases z
  · trivial
  · exact False.elim h
  · exact False.elim h
  · rcases h with ⟨eq,n,pos⟩;exact ⟨(keepGet pre _ (List.getElem?_eq_some_iff.mp eq).1).trans eq,n,pos⟩

private theorem idIn {L : List ParseSymbol} {ids ws} (spelling : spells L ids ws) (i : ℕ) (h:i∈ids) : i<L.length := by
  induction spelling with
  | nil => cases h
  | cons eq _ ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact (List.getElem?_eq_some_iff.mp eq).1
    · exact ih tail
private theorem endpointIn {L : List ParseSymbol} {p z} (h : relates L p z) (v : Packet) (hv:v∈p.toList) : v.1<L.length := by
  cases p with
  | none => simp at hv
  | some p =>
    have eq : v=p := by simpa using hv
    subst v
    cases z with
    | none => exact False.elim h
    | some row => exact (List.getElem?_eq_some_iff.mp h.1).1
private theorem memberIn (a : Invocation) (left : spells a.vocab a.job.plan.leftIds a.arm.left) (right : spells a.vocab a.job.plan.rightIds a.arm.right)
    (le : relates a.vocab a.job.plan.leftEnd a.arm.l) (re : relates a.vocab a.job.plan.rightEnd a.arm.r) :
    ∀p∈a.job.plan.items,p.1<a.vocab.length := by
  intro p h;simp only [Plan.items,blocks,List.mem_append] at h
  rcases h with ((h|h)|h)|h
  · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h;exact idIn left i hi
  · exact endpointIn le p h
  · exact endpointIn re p h
  · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h;exact idIn right i hi
private theorem keyIn (j : Job) (z : ℕ) (h : z∈j.ids) : ∃p∈j.plan.items,z=p.1 := by
  obtain ⟨g,mode,B,top,last,w,side,t⟩:=j
  cases mode with
  | runs =>
    obtain ⟨b,hb,hx⟩:=List.mem_flatMap.mp h;exact ⟨b,hb,List.eq_of_mem_replicate hx⟩
  | pairs =>
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h;exact ⟨b,hb,rfl⟩
private theorem growCorrect (a : Invocation) (L' : List ParseSymbol) (pre : a.vocab <+: L')
    (w : ∀i x,a.vocab[i]?=some x → a.job.w i=x.spell.length)
    (side : a.job.mode=Pass.pairs → ∀i x,a.vocab[i]?=some x → (a.job.side i=true ↔ x∈a.partition)) :
    (∀i x,L'[i]?=some x → growWidth a L' i=x.spell.length) ∧
    (a.job.mode=Pass.pairs → ∀i x,L'[i]?=some x → (growSide a L' i=true ↔ x∈a.partition)) := by
  constructor
  · intro i x hit;by_cases old : i<a.vocab.length
    · rw [keepGet pre _ old] at hit;simpa [growWidth,old] using w i x hit
    · simp [growWidth,old,hit]
  · intro mode i x hit;by_cases old : i<a.vocab.length
    · rw [keepGet pre _ old] at hit;simpa [growSide,old] using side mode i x hit
    · simp [growSide,old,hit]
private theorem cellReg {R header off v : ℕ} (s : NatState) (r63 : s.mem 63=header) (low : 128 ≤ header)
    (cap : header+off<R) (eq : s.mem (header+off)=v) (small : v<R) : V R s (cell 63 off) v := by
  have raw : (cell 63 off).eval s.mem=v := by simpa [cell,pointer,Expr.eval,Op.nat,r63] using eq
  refine ⟨?_,raw⟩
  exact ⟨⟨⟨Or.inl (by decide),by omega⟩,by change off<R;omega⟩,Or.inr (by change 128 ≤ s.mem 63+off;omega),raw.trans_lt small⟩
private theorem moveToRight {R header inst start rows} (s : NatState) (lo : 128 ≤ header) (hc : header+11<R) (ic : inst+8<R)
    (ss : start<R) (rs : rows<R) (r63 : s.mem 63=header) (r62 : s.mem 62=inst)
    (slot7 : s.mem (header+7)=start) (slot8 : s.mem (header+8)=rows) :
    ∃ d : NatState,BEval R nextArm s 4 d ∧ d.mem 62=inst+8 ∧ d.mem (header+9)=start ∧ d.mem (header+10)=rows ∧ d.mem (header+6)=start ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀i,i≠62 → i≠header+9 → i≠header+10 → i≠header+6 → d.mem i=s.mem i := by
  let a:=s.put (header+9) start
  let b:=a.put (header+10) rows
  let c:=b.put (header+6) start
  let d:=c.put 62 (inst+8)
  have f {i} (h : i≠header+9) : a.mem i=s.mem i := putEq _ _ _ _ h
  have g {i} (h : i≠header+10) : b.mem i=a.mem i := putEq _ _ _ _ h
  have k {i} (h : i≠header+6) : c.mem i=b.mem i := putEq _ _ _ _ h
  have m {i} (h : i≠62) : d.mem i=c.mem i := putEq _ _ _ _ h
  have a63 := (f (by omega : 63≠header+9)).trans r63
  have b63 := (g (by omega : 63≠header+10)).trans a63
  have c62 := (k (by omega : 62≠header+6)).trans ((g (by omega)).trans ((f (by omega)).trans r62))
  have p7:=cellReg s r63 lo (by omega) slot7 ss
  have p8:=cellReg a a63 lo (by omega) ((f (by omega)).trans slot8) rs
  have p7':=cellReg b b63 lo (by omega) ((g (by omega)).trans ((f (by omega)).trans slot7)) ss
  have bump : BEval R (.set 62 (reg 62+8)) c 1 d := by
    change BEval _ _ _ _ (c.put 62 (inst+8));rw [←c62];exact .set ⟨⟨Or.inl (by decide),by omega⟩,by change 8<R;omega⟩
  refine ⟨d,.seq (storeVal (off:=9) s r63 lo (by omega) p7 rfl) (.seq (storeVal (off:=10) a a63 lo (by omega) p8 rfl) (.seq (storeVal (off:=6) b b63 lo (by omega) p7' rfl) bump)),
    by simp [d,NatState.put],?_,?_,?_,rfl,rfl,fun i a b c e=>(m a).trans ((k e).trans ((g c).trans (f b)))⟩
  · rw [m (by omega),k (by omega),g (by omega)];simp [a,NatState.put]
  · rw [m (by omega),k (by omega)];simp [b,NatState.put]
  · rw [m (by omega)];simp [c,NatState.put]
private theorem buildReady (R : ℕ) (r : Invocation) (base old : NatState) (t : Table) (L : List ParseSymbol) (top last root : ℕ)
    (ready : r.ready R old) (pre : r.vocab <+: L) (model : models t L) (topLow : 128 ≤ top)
    (lastOld : last≤r.job.last) (cnt : count t+r.job.n+1<R)
    (heap : top+wordCharge (count t+r.job.n)*r.job.n<r.job.plan.dst) (scratch : r.job.plan.dst+9*r.job.n≤last)
    (i62 : base.mem 62=r.instruction) (h63 : base.mem 63=r.header)
    (iw : wordsAt base.mem r.instruction (r.arm.words r.name))
    (hw : wordsAt base.mem r.header [r.job.plan.widthBase,r.job.plan.sideBase,r.job.base,top,root,r.job.plan.dst,last])
    (rt : optionPlaced r.job.base R top (base.put 50 root) 50 t)
    (stable : ∀p n,(p=r.job.plan.widthBase ∧ n=r.job.plan.radix ∨ p=r.job.plan.sideBase ∧ n=r.job.plan.radix ∨
      p=r.job.plan.leftBase ∧ n=6*r.job.plan.leftIds.length ∨ p=r.job.plan.rightBase ∧ n=6*r.job.plan.rightIds.length) →
      ∀i,p ≤ i → i<p+n → base.mem i=old.mem i) : (advance r t L top last).ready R base := by
  obtain ⟨good,safe,bf,big,len,small,raw,_,_,hl,hc,il,ic,sep,_,_,cap,_,_,_,_,left,right,la,rb,lr,rr,le,re,lh,rh,plane,_,widths,side,ifit⟩:=ready
  have inside:=memberIn r la rb lr rr
  have sameW {p : Packet} (hit : p∈r.job.plan.items) : growWidth r L p.1=r.job.w p.1 := by simp [growWidth,inside p hit]
  have sameS {p : Packet} (hit : p∈r.job.plan.items) : growSide r L p.1=r.job.side p.1 := by simp [growSide,inside p hit]
  obtain ⟨wl,wh,sl,sh,ll,le',rl,re',uc,all⟩:=good
  have newGood : r.job.plan.good R (growWidth r L) := ⟨wl,wh,sl,sh,ll,le',rl,re',uc,fun p hp=>by rw [sameW hp];exact all p hp⟩
  have wmass : mass (growWidth r L) r.job.ids=mass r.job.w r.job.ids := by
    unfold mass;congr 1;apply List.map_congr_left;intro z hz
    obtain ⟨p,hp,rfl⟩:=keyIn _ _ hz;exact sameW hp
  have eqTable {p n : ℕ} (a : p=r.job.plan.widthBase ∧ n=r.job.plan.radix ∨ p=r.job.plan.sideBase ∧ n=r.job.plan.radix ∨
      p=r.job.plan.leftBase ∧ n=6*r.job.plan.leftIds.length ∨ p=r.job.plan.rightBase ∧ n=6*r.job.plan.rightIds.length) := stable p n a
  have moveHandles (xs : List ℕ) (p : ℕ) (h : Handles old.mem p xs) (eq : ∀i,p ≤ i → i<p+6*xs.length → base.mem i=old.mem i) : Handles base.mem p xs := by
    induction xs generalizing p with
    | nil=>trivial
    | cons x xs ih=>simp only [List.length_cons] at eq;exact ⟨(eq _ (by omega) (by omega)).trans h.1,ih _ h.2 (fun i a b=>eq _ (by omega) (by omega))⟩
  have leftRows:=moveHandles _ _ lh (eqTable (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  have rightRows:=moveHandles _ _ rh (eqTable (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))
  have tab (p : Packet) (hit : p∈r.job.plan.items) :
      base.mem (r.job.plan.widthBase+p.1)=growWidth r L p.1 ∧ base.mem (r.job.plan.sideBase+p.1)=NativeSubstringPassInput.flag (growSide r L) p.1 := by
    have fits:=(all p hit).1
    have a:=eqTable (Or.inl ⟨rfl,rfl⟩) (r.job.plan.widthBase+p.1) (by omega) (by omega)
    have b:=eqTable (Or.inr (Or.inl ⟨rfl,rfl⟩)) (r.job.plan.sideBase+p.1) (by omega) (by omega)
    simp only [NativeSubstringPassInput.flag,sameS hit,sameW hit,a,b]
    exact plane p hit
  have extended:=growCorrect r L pre widths side
  exact ⟨newGood,safe,bf,big,len,small,wmass ▸ raw,cnt,topLow,lastOld.trans hl,hc,lastOld.trans il,ic,sep,
    heap,scratch,lastOld.trans_lt cap,i62,h63,iw,⟨root,hw,rt⟩,left,right,preserveSpells pre la,preserveSpells pre rb,preserveEnd pre lr,preserveEnd pre rr,
    le,re,leftRows,rightRows,tab,model,extended.1,extended.2,ifit⟩
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000
private theorem budMono {N M} (n : ℕ) (h:N≤M) : budget N n≤budget M n := by
  have a:=(charges h).2
  have b:=Nat.mul_le_mul_right n (Nat.add_le_add_right a 16)
  simpa [budget,work] using Nat.add_le_add_left (Nat.add_le_add_right b 3) (6*n+5)
private theorem scratchLow {i : ℕ} (h : 128 ≤ i) : i∉changed := by
  unfold changed used registers fillRegs internRegs spliceRegisters splitRegisters joinWorkRegs
  simp [loaderPairs];omega
private theorem execBoth {R : ℕ} (a : Batch) (s : NatState) (ready : a.ready R s) : a.result R s := by
  obtain ⟨l,r⟩:=a
  let old:=s.put 62 r.instruction
  obtain ⟨layout,leftReady,rightReady⟩:=ready
  change l.ready R s at leftReady
  dsimp only [Batch.layout] at layout
  change r.ready R old at rightReady
  obtain ⟨heq,ieq,mode,radix,topEq,tEq,lastEq,vocabEq,dstEq,widthEq,sideEq,maxFit,reserve,space,hcap,unlap,sw,sb,sl,sr⟩:=layout
  let M:=count l.job.t+(l.job.n+r.job.n)
  let ceiling:=l.job.top+wordCharge M*(l.job.n+r.job.n)
  change M+1<R at maxFit
  change ceiling<r.job.plan.dst at reserve
  change r.job.plan.dst+9*(l.job.n+r.job.n)≤l.job.last at space
  have Nl : l.job.N≤M := by simp [Job.N,M]
  obtain ⟨kl,wl,u,L,klBound,wlBound,actL,outputL,ui,uo,leftFrame⟩:=native_execute_substring_compression_job.1 R l s leftReady
  obtain ⟨lGood,_,_,_,_,lpos,_,_,lLow,lheader,_,linst,_,_,_,_,lcap,l62,l63,_,⟨oldRoot,lhw,_⟩,_,_,_,_,_,_,_,_,_,_,_,original,_,_,_⟩:=leftReady
  obtain ⟨pre,model,spelled,lim,lspans,top3,root4,start7,rows8,sz,buf,tree⟩:=outputL
  let start:=u.mem 61
  let newTable:=(pack l.job.t l.job.rows).2
  have lrCount:=rowCount l.job (fun p hp=>(lpos p hp).1)
  have tCount:=packCount l.job.rows l.job.t original.1
  have Nr : count newTable+r.job.n≤M := by dsimp [newTable,M];omega
  have upL:=Nat.mul_le_mul_right l.job.n (charges Nl).1
  have upR:=Nat.mul_le_mul_right r.job.n (charges Nr).1
  have dualBudget : l.job.top+wl+wordCharge (count newTable+r.job.n)*r.job.n≤ceiling := by dsimp [ceiling];rw [Nat.mul_add];omega
  have heapCeil : l.job.top+wl≤ceiling := by omega
  have topLim : l.job.top+wl<r.job.plan.dst := by omega
  have dl : l.job.plan.dst+9*(l.job.n+r.job.n)≤l.job.last := dstEq ▸ space
  have beforeSpace : 128 ≤ l.job.plan.dst := by rw [←dstEq];omega
  change start+6*l.job.rows.length=l.job.last at sz
  have startHigh : r.job.plan.dst+9*r.job.n ≤ start := by omega
  have startHighL : l.job.plan.dst≤u.mem 61 := by change l.job.plan.dst ≤ start;omega
  have hc : 128 ≤ l.header := by omega
  have ic : 128 ≤ l.instruction := by omega
  have keepU (i : ℕ) (tiny : i<64) (clear : i∉changed) := leftFrame i clear (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
  have u62 := (keepU 62 (by decide) (by decide)).trans l62
  have u63 := (keepU 63 (by decide) (by decide)).trans l63
  have wstart : start<R := by omega
  have rsize : l.job.rows.length<R := by omega
  obtain ⟨v,move,v62,v9,v10,v6,vi,vo,vf⟩:=moveToRight u hc hcap (by omega : l.instruction+8<R) wstart rsize u63 u62 start7 rows8
  have r63 : v.mem 63=r.header := ((vf 63 (by decide) (by omega) (by omega) (by omega)).trans u63).trans heq
  have v62' : v.mem 62=r.instruction := v62.trans ieq.symm
  have oldMem (i : ℕ) (h : i≠62) : old.mem i=s.mem i := putEq _ _ _ _ h
  have highUnchanged (i : ℕ) (high : l.job.last ≤ i) (large : 128 ≤ i)
      (n3 : i≠l.header+3) (n4 : i≠l.header+4) (n6 : i≠l.header+6) (n7 : i≠l.header+7) (n8 : i≠l.header+8)
      (n9 : i≠l.header+9) (n10 : i≠l.header+10) : v.mem i=s.mem i := by
    have reg : i∉changed := scratchLow (by omega)
    exact (vf i (by omega) n9 n10 n6).trans (leftFrame i reg (.inr (by omega)) (.inr high) (.inr (by omega)) n3 n4 n7 n8)
  have rInst : wordsAt v.mem r.instruction (r.arm.words r.name) := by
    have rwds:=rightReady.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    change wordsAt old.mem r.instruction (r.arm.words r.name) at rwds
    apply arrChange rwds
    intro i low high
    change i<r.instruction+8 at high
    exact (highUnchanged i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (oldMem i (by omega)).symm
  have plain (i : ℕ) (h : i<7) (h3:i≠3) (h4:i≠4) (h6:i≠6) := highUnchanged (l.header+i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h3 := (vf (l.header+3) (by omega) (by omega) (by omega) (by omega)).trans top3
  have h4 := (vf (l.header+4) (by omega) (by omega) (by omega) (by omega)).trans root4
  have hwrite : wordsAt v.mem r.header [r.job.plan.widthBase,r.job.plan.sideBase,r.job.base,l.job.top+wl,u.mem 50,r.job.plan.dst,start] := by
    rw [←heq,widthEq,sideEq,radix,dstEq]
    intro i hi;change i<7 at hi;interval_cases i
    · exact (plain 0 (by decide) (by decide) (by decide) (by decide)).trans (lhw 0 (by change 0<7;decide))
    · exact (plain 1 (by decide) (by decide) (by decide) (by decide)).trans (lhw 1 (by change 1<7;decide))
    · exact (plain 2 (by decide) (by decide) (by decide) (by decide)).trans (lhw 2 (by change 2<7;decide))
    · exact h3
    · exact h4
    · exact (plain 5 (by decide) (by decide) (by decide) (by decide)).trans (lhw 5 (by change 5<7;decide))
    · exact v6
  have tree' : optionPlaced r.job.base R (l.job.top+wl) (v.put 50 (u.mem 50)) 50 newTable := by
    rw [radix]
    exact optTransport _ u _ 50 50 tree le_rfl (by simp [NatState.put]) (fun i lo hi=>(putEq _ _ _ _ (by omega)).trans (vf i (by omega) (by omega) (by omega) (by omega)))
  have rGood:=rightReady.1
  obtain ⟨wLow,wHigh,sLow,sHigh,leftLow,leftHigh,rightLow,rightHigh,_,_⟩:=rGood
  have imm (p n : ℕ) (which : p=r.job.plan.widthBase ∧ n=r.job.plan.radix ∨ p=r.job.plan.sideBase ∧ n=r.job.plan.radix ∨
      p=r.job.plan.leftBase ∧ n=6*r.job.plan.leftIds.length ∨ p=r.job.plan.rightBase ∧ n=6*r.job.plan.rightIds.length) :
      ∀i,p ≤ i → i<p+n → v.mem i=old.mem i := by
    have ⟨large,upper,range⟩ : 128≤p ∧ p+n≤r.job.plan.dst ∧ (p+n≤l.job.top ∨ ceiling≤p) := by
      rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      exacts [⟨wLow,wHigh,sw⟩,⟨sLow,sHigh,sb⟩,⟨leftLow,leftHigh,sl⟩,⟨rightLow,rightHigh,sr⟩]
    intro i lo hi
    have reg : i∉changed := scratchLow (by omega)
    exact (vf i (by omega) (by omega) (by omega) (by omega)).trans ((leftFrame i reg (by omega) (.inl (by omega)) (.inl (by omega)) (by omega) (by omega) (by omega) (by omega)).trans (oldMem i (by omega)).symm)
  let next:=advance r newTable L (l.job.top+wl) start
  have nextReady : next.ready R v := buildReady R r v old newTable L _ start _ rightReady (vocabEq.symm ▸ pre) model (by omega)
    (by omega) (by omega) (by omega) startHigh v62' r63 rInst hwrite tree' imm
  obtain ⟨kr,wr,d,L',krBound,wrBound,actR,outputR,doi,doo,frameR⟩:=native_execute_substring_compression_job.1 R next v nextReady
  change BEval R (NativeSubstringArmExecution.program r.job.mode) v kr d at actR
  rw [mode] at actR
  change wr≤wordCharge (count newTable+r.job.n)*r.job.n at wrBound
  change kr≤budget (count newTable+r.job.n) r.job.n+21 at krBound
  have kl' := budMono l.job.n Nl
  have kr' := budMono r.job.n Nr
  have wlim : wl+wr≤wordCharge M*(l.job.n+r.job.n) := by rw [Nat.mul_add];omega
  have szR:=outputR.2.2.2.2.2.2.2.2.2.1
  change d.mem 61+6*next.job.rows.length=start at szR
  have rbound:=rowCount next.job (fun p hp=>(nextReady.2.2.2.2.2.1 p hp).1)
  change next.job.rows.length≤r.job.n at rbound
  have dlow : r.job.plan.dst≤d.mem 61 := by omega
  have fR (i : ℕ) (nr : i∉changed) (ar : i<l.job.top+wl ∨ l.job.top+wl+wr ≤ i)
      (ext : i<d.mem 61 ∨ start ≤ i) (buf : i<r.job.plan.dst ∨ r.job.plan.dst+3*r.job.n ≤ i)
      (n3:i≠r.header+3) (n4:i≠r.header+4) (n7:i≠r.header+7) (n8:i≠r.header+8) := frameR i nr ar ext buf n3 n4 n7 n8
  have oldSlots (i : ℕ) (hi : 9 ≤ i ∧ i≤10) : d.mem (l.header+i)=v.mem (l.header+i) := by
    have nonReg : l.header+i∉changed := scratchLow (by omega)
    exact fR _ nonReg (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
  have still : wordsAt d.mem start (named l.job.w l.job.t l.job.rows) := by
    apply arrChange buf
    intro i lo hi;rw [namedLen] at hi
    have nonReg : i∉changed := scratchLow (by omega)
    exact (fR i nonReg (.inr (by omega)) (.inr lo) (.inr (by omega)) (by omega) (by omega) (by omega) (by omega)).trans (vf i (by omega) (by omega) (by omega) (by omega))
  refine ⟨_,wl,wr,start,u,d,L,L',by change kl+(4+kr)≤budget M l.job.n+budget M r.job.n+46;omega,wlim,.seq actL (.seq move actR),
    ⟨pre,model,spelled,lim,lspans,top3,root4,start7,rows8,sz,buf,tree⟩,rfl,outputR,(oldSlots 9 (by decide)).trans v9,(oldSlots 10 (by decide)).trans v10,still,doi.trans (vi.trans ui),doo.trans (vo.trans uo),?_⟩
  intro i clear ar work header
  change i<l.job.top ∨ l.job.top+(wl+wr) ≤ i at ar
  change i<l.job.plan.dst ∨ l.job.last ≤ i at work
  change i<l.header+3 ∨ l.header+11 ≤ i at header
  have far : i<start ∨ l.job.last ≤ i := by omega
  have nr : i∉changed := fun h=>clear (Finset.mem_insert_of_mem h)
  have n62 : i≠62 := fun eq=>clear (eq ▸ Finset.mem_insert_self ..)
  exact (fR i nr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
    ((vf i n62 (by omega) (by omega) (by omega)).trans (leftFrame i nr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

theorem solution : NativeSubstringJobPair.Spec := by
  refine ⟨fun _ => execBoth,?_⟩
  intro mode;refine ⟨native_execute_substring_compression_job.2 mode,?_,native_execute_substring_compression_job.2 mode⟩
  dsimp [nextArm,pointer,cell,Cmd.room,Expr.need];repeat' apply And.intro;all_goals decide

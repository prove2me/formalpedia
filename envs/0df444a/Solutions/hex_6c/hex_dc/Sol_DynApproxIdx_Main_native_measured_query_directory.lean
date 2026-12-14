-- Prove2me | solution 1 for DynApproxIdx.Main.native_measured_query_directory
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:41:10.131235+00:00
-- url     : https://prove2.me/submissions/0ffd4d0b-6730-443b-8b30-86825fac2477

import Definitions.hex_f4.hex_c5.Def_DynApproxIdx_Main_NativeMeasuredQueryDirectory
import Theorems.hex_44.hex_bd.Thm_DynApproxIdx_Main_native_parse_info_companion

open DynApproxIdx.Main DynApproxIdx.Main.NativeMeasuredQueryDirectory
open DynApproxIdx.Main.NativeLiteralSliceEqual (Directory Round Side RowSource Terminal)
open DynApproxIdx.Main.NativeFixedScaleWindowQuery (space)
open DynApproxIdx.Main.FixedScaleQueryArena (frame)
open DynApproxIdx.Main.FixedScaleController (PassRow rowAddress rowAt)
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeCompanionReplay DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.MeasuredCompanionSweep
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open DynApproxIdx.Main DynApproxIdx.Main.PreparedParseContexts DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.RangeTree.RAM DynBrooks
open DynApproxIdx.Main.MeasuredAnchorRAMLookup (weight Axis)
open DynApproxIdx.Main.MeasuredSpliceCompanion (weighted)
open DynApproxIdx.Main.NativeCompanionReplay (summary)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
private theorem facts {a : Arena} (ok : Enough a) :
    a.B<a.R ∧ 128 ≤ a.limit ∧ a.limit ≤ a.C ∧ a.C+32*a.limit+32 ≤ a.jobs ∧ a.jobs+a.limit+1<a.R ∧ a.heightBound+1<a.R := ok
private theorem header {B R hi m p} (t : Bin) (s : placed B R hi m p t) :
    128 ≤ p ∧ p+13 ≤ hi ∧ (∀ j : Fin 13,m (p+j)=(t.fields (m (p+5)) (m (p+6)))[j.val]!) := by
  cases t <;> exact ⟨s.1,s.2.1,s.2.2.1⟩
private theorem keys_unique {x y : OrderedNameTable.Key} (h : NativeOrderedLookup.parts x=NativeOrderedLookup.parts y) : x=y := by
  cases x <;> cases y <;> simp_all [NativeOrderedLookup.parts]
private theorem unique_shape {B R hi m p} (t : Bin) (s : SignatureArena.placed B R hi m p t) :
    ∀u,SignatureArena.placed B R hi m p u → t=u := by
  induction t generalizing p with
  | tip k id=>
    intro u found;have row:=(header _ s).2.2
    cases u with
    | tip key n=>
      have other:=(header _ found).2.2
      have n1 : m (p+1)=id := row 1
      have n2 : m (p+1)=n :=other 1
      have e1 : m (p+2)=(NativeOrderedLookup.parts k).1 := row 2
      have e2 : m (p+2)=(NativeOrderedLookup.parts key).1 :=other 2
      have f1 : m (p+3)=(NativeOrderedLookup.parts k).2.1 := row 3
      have f2 : m (p+3)=(NativeOrderedLookup.parts key).2.1 :=other 3
      have g1 : m (p+4)=(NativeOrderedLookup.parts k).2.2 := row 4
      have g2 : m (p+4)=(NativeOrderedLookup.parts key).2.2 :=other 4
      obtain rfl : k=key := keys_unique (Prod.ext (e1.symm.trans e2) (Prod.ext (f1.symm.trans f2) (g1.symm.trans g2)))
      rw [n1.symm.trans n2]
    | fork ar a b=>have x : m p=0 :=row 0;have y : m p=1 :=(header _ found).2.2 0;omega
  | fork ar a b ia ib=>
    intro u found;have row:=(header _ s).2.2
    cases u with
    | tip k n=>have x : m p=1 :=row 0;have y : m p=0 :=(header _ found).2.2 0;omega
    | fork n x y=>
      have l:=ia s.2.2.2.1 x found.2.2.2.1
      have r:=ib s.2.2.2.2 y found.2.2.2.2
      have e : m (p+7)=ar := row 7;have f : m (p+7)=n :=(header _ found).2.2 7
      rw [l,r,e.symm.trans f]


private theorem sizes (dec : ℕ→ParseSymbol) (t : Bin) :
    (word dec t).length=size t ∧ size t=weight .rows (weighted t) ∧ word dec t≠[] := by
  induction t with
  | tip=>simp [word,size,weighted,weight]
  | fork deg a b ia ib=>simp [word,size,weighted,weight,ia,ib]

private theorem decoder_names (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (t : Bin) (good : faithful op dec name t) :
    ∀z∈word dec t,dec (name z)=z := by
  induction t with
  | tip k id=>intro s hs;have eq : s=dec id := List.mem_singleton.mp hs;subst s;rw [good.1]
  | fork deg a b ia ib=>
    intro z h;rcases List.mem_append.mp h with l|r
    · exact ia good.1 z l
    · exact ib good.2 z r
private theorem injNames (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (t : Bin) (good : faithful op dec name t) :
    ∀z∈word dec t,∀v∈word dec t,name z=name v → z=v := by
  intro z hz v hv eq;have inv:=decoder_names op dec name t good
  exact (inv z hz).symm.trans ((congrArg dec eq).trans (inv v hv))

private theorem actualSummary (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (t : Bin) (good : faithful op dec name t) :
    summary (NativeParseInfo.kind op) t=numeric op name (word dec t) := by
  induction t with
  | tip k id=>
    obtain ⟨nm,raw,flag⟩:=good
    rw [summary,word,raw,flag];simpa only [nm,numeric] using native_parse_info_companion.2.1 op name (dec id)
  | fork ar a b ia ib=>
    rw [summary,word,ia good.1,ib good.2]
    exact native_parse_info_companion.2.2 op name (word dec a) (word dec b) (sizes dec a).2.2 (sizes dec b).2.2
      (injNames op dec name (.fork ar a b) good)

private theorem fullBudget (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) {B R top m p} (t : Bin)
    (heap : placed B R top m p t) (good : faithful op dec name t) (pop : weight .rows (weighted t)<R) (letters : weight .letters (weighted t)<R) :
    Budget R name (word dec t) := by
  refine ⟨(sizes dec t).1.trans_lt ((sizes dec t).2.1.trans_lt pop),?_,?_,injNames op dec name t good⟩
  · have eq : (fragmentSpelling (word dec t)).length=weight .letters (weighted t) := by
      clear heap pop letters
      induction t with
      | tip k id=>simpa [word,fragmentSpelling,weight,weighted,MeasuredAnchorRAMLookup.rowPayload] using good.2.1.symm
      | fork ar a b ia ib=>simp [word,fragmentSpelling,List.flatMap_append,weighted,weight,←ia good.1,←ib good.2]
    exact eq.trans_lt letters
  · clear pop letters
    induction t generalizing p with
    | tip k id=>
      intro z mem;have eq : z=dec id := List.mem_singleton.mp mem;subst z;rw [good.1];exact heap.2.2.2.2
    | fork ar a b ia ib=>
      intro z hz;rcases List.mem_append.mp hz with l|r
      · exact ia heap.2.2.2.1 good.1 z l
      · exact ib heap.2.2.2.2 good.2 z r

private theorem tree_ready (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (a : Arena) (top q : ℕ)
    (m : ℕ→ℕ) (done : Finset ℕ) (en : Enough a) (cap : top ≤ a.limit) (after : MeasuredSpliceCompanion.base a.C a.limit+32 ≤ q)
    (store : Healthy (NativeParseInfo.kind op) a top m done) (p : ℕ) (t : Bin) (heap : placed a.B a.R top m p t)
    (good : faithful op dec name t) (ready : p∈done) (pop : weight .rows (weighted t)<a.R)
    (current : ℕ→ℕ) (agree : Retained a done ⟨m,[],[]⟩ ⟨current,[],[]⟩) :
    treeAt a.R a.C q (fun z=>numeric op name (word dec z)) current p t := by
  have H:=facts en
  obtain ⟨known,placedK,record,child⟩:=store.1 p ready
  obtain rfl:=unique_shape t heap known placedK
  have P:=header t heap
  have own : NativeParseInfo.stored current (NativeContextRead.base a.C p) (numeric op name (word dec t)) := by
    rw [←actualSummary op dec name t good]
    intro j hj
    have small : j<9 := by simpa [NativeParseInfo.Summary.words] using hj
    exact ((agree p ready).2.2 j small).trans (record.2 j hj)
  have sizeCount : (numeric op name (word dec t)).count=size t := by exact (sizes dec t).1
  have addresses : p+7 ≤ q ∧ 128 ≤ NativeContextRead.base a.C p ∧ NativeContextRead.base a.C p+19 ≤ q := by
    unfold MeasuredSpliceCompanion.base at after;unfold NativeContextRead.base;omega
  cases t with
  | tip k id=>exact ⟨P.1,addresses.1,addresses.2.1,addresses.2.2,own,sizeCount,(sizes dec _).2.1.trans_lt pop,trivial⟩
  | fork deg l r=>
    refine ⟨P.1,addresses.1,addresses.2.1,addresses.2.2,own,sizeCount,(sizes dec _).2.1.trans_lt pop,?_⟩
    have hL:=header _ heap
    change treeAt _ _ _ _ current (current (p+5)) _ ∧ treeAt _ _ _ _ current (current (p+6)) _
    have agreeL : current (p+5)=m (p+5) := (agree p ready).1
    have agreeR : current (p+6)=m (p+6) := (agree p ready).2.1
    rw [agreeL,agreeR]
    change weight .rows (weighted l)+weight .rows (weighted r)<a.R at pop
    exact ⟨tree_ready op dec name a top q m done en cap after store _ l heap.2.2.2.1 good.1 child.1 (by omega) current agree,
      tree_ready op dec name a top q m done en cap after store _ r heap.2.2.2.2 good.2 child.2 (by omega) current agree⟩
termination_by t

private theorem weights_fit {R p : ℕ} {m : ℕ→ℕ} (t : MeasuredAnchorRAMLookup.Tree) (repr : MeasuredAnchorRAMLookup.stored R m p t) :
    ∀ axis,weight axis t<R := by cases t <;> exact fun d=>(repr.1.2.2 d).2


private theorem rowReady (op : FragmentPass) (a : Arena) (top q D j r : ℕ)
    (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol) (x : Table) (done : Finset ℕ)
    (u s : NatState) (row : PassRow) (xs : List ParseSymbol)
    (layout : Enough a) (cap : top ≤ a.limit) (after : MeasuredSpliceCompanion.base a.C a.limit+32 ≤ q)
    (heap : optionPlaced a.B a.R top u r x) (ready : rootReady u.mem done r x)
    (lookup : lookupReady (NativeParseInfo.kind op) a u.mem r x)
    (healthy : Healthy (NativeParseInfo.kind op) a top u.mem done)
    (good : ∀t∈x,faithful op inv name (SignatureArena.encode t))
    (survives : Retained a done u s)
    (low : 128 ≤ D) (high : rowAddress D j+5 ≤ q) (entry : rowAt s.mem D j row)
    (src : row.source=u.mem r) (comp : row.companion=a.C)
    (mode : row.half=NativeLiteralSliceEqual.half op) (count : row.population=xs.length)
    (content : NativeFragmentEndpoint.words inv (tree x)=xs) :
    RowSource a.R q (rowAddress D j) name inv op xs ⟨row,tree x,inv⟩ s.mem := by
  have en:=facts layout
  have start : 128 ≤ rowAddress D j := by unfold rowAddress;omega
  have rootFit : row.source<a.R := by
    rw [src]
    cases x with
    | none => have z : u.mem r=0:=heap;omega
    | some t => have bound:=(header _ heap).2.1;omega
  have planeFit : row.companion<a.R := by rw [comp];omega
  refine ⟨start,high,?_,rootFit,planeFit,count,mode,content,?_,?_⟩
  · intro l
    exact entry l
  · change NativeFragmentEndpoint.Frontier a.R row.companion q op inv name s.mem row.source (tree x)
    rw [src,comp]
    cases x with
    | none => trivial
    | some t =>
      have valid:=good t (by simp)
      have pop:=weights_fit _ lookup.1 Axis.rows
      have mass:=weights_fit _ lookup.1 Axis.letters
      exact ⟨tree_ready op inv name a top q u.mem done layout cap after healthy _ _ heap valid ready pop
        s.mem survives,fullBudget op inv name _ heap valid pop mass⟩
  · rw [←content]
    cases x with
    | none => intro z hz;cases hz
    | some t =>
      have valid:=good t (by simp)
      have pop:=weights_fit _ lookup.1 Axis.rows
      have mass:=weights_fit _ lookup.1 Axis.letters
      have budget:=fullBudget op inv name _ heap valid pop mass
      exact fun z hz=>⟨budget.names z hz,decoder_names op inv name _ valid z hz⟩

private theorem sizesAt (U H : ℕ) (floor : 256≤U) :
    128 ≤ FixedScaleQueryArena.directory U H ∧
    FixedScaleQueryArena.directory U H+5*H ≤ space U H ∧
    FixedScaleController.directory+5*H ≤ space U H ∧
    DualPatchFringes.scratch U+16 ≤ space U H ∧ 128 ≤ frame U H := by
  have large : 9*U ≤ FixedScaleQueryArena.limit U H := by unfold FixedScaleQueryArena.limit;omega
  have count : H ≤ FixedScaleQueryArena.limit U H := by
    have h : H ≤ (96+2*H)*U := (by omega : H ≤ 96+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
    unfold FixedScaleQueryArena.limit NativePermanentEditLayout.inverse NativePermanentEditLayout.start
    omega
  unfold FixedScaleQueryArena.directory space FixedScaleQueryArena.frame FixedScaleController.directory DualPatchFringes.scratch
  omega

private theorem nextPattern (R U H j : ℕ) (op : FragmentPass) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (xs : List ParseSymbol) (s : NatState) (floor : 256≤U) (first : j<H)
    (ready : QueryRow R U H j op name inv xs s) :
    ∃side,RowSource R (space U H) (rowAddress (FixedScaleQueryArena.directory U H) j)
      name inv op xs side s.mem := by
  obtain ⟨B,depth,lo,n,plane,x,done,u,layout,cap,result,good,content,entry,retained⟩:=ready
  let a:=FixedScaleQueryArena.arena R B U H depth (NativeParseInfo.kind op)
  obtain ⟨low,room,_,_,_⟩:=sizesAt U H floor
  have high : rowAddress (FixedScaleQueryArena.directory U H) j+5 ≤ space U H := by
    unfold rowAddress
    omega
  have after : MeasuredSpliceCompanion.base a.C a.limit+32 ≤ space U H := by
    unfold a FixedScaleQueryArena.arena
    cases NativeParseInfo.kind op <;>
      simp only [MeasuredSpliceCompanion.base,FixedScaleQueryArena.companion,space,FixedScaleQueryArena.frame] <;> omega
  obtain ⟨_,placed,root,health,lookup⟩:=result
  exact ⟨_,rowReady op a (lo+n) (space U H) (FixedScaleQueryArena.directory U H) j 54 name inv
    x done u s ⟨u.mem 54,xs.length,NativeLiteralSliceEqual.half op,plane,a.C⟩ xs
    layout cap after placed root lookup health good retained low high entry rfl rfl rfl rfl content⟩

private theorem nextText {R U H B top : ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
    {ops : ℕ → FragmentPass} {rows : ℕ → PassRow} {xs : ℕ → Table} {done : Pass → Finset ℕ}
    {P T : List ℕ} {s : NatState} (input : NativeMeasuredQueryDirectory.Input R U H B top name inv ops rows xs done P T s)
    (j : ℕ) (first : j<H) :
    ∃side,RowSource R (space U H) (rowAddress FixedScaleController.directory j)
      name inv (ops j) (layer ops T j) side s.mem := by
  let a:=NativeParseLevels.arenaAt ops (NativeParseLevelsInit.arenas R B (67*U) U H) j
  have scale : a.R=R := by
    unfold a NativeParseLevels.arenaAt
    cases NativeParseInfo.kind (ops j) <;> rfl
  obtain ⟨_,_,room,bound,_⟩:=sizesAt U H input.scale
  have high : rowAddress FixedScaleController.directory j+5 ≤ space U H := by
    unfold rowAddress
    omega
  obtain ⟨layout,cap,_,_,_,after,comp,_,_,entry,placed,health,root,lookup,good⟩:=input.image.levels j first
  obtain ⟨mode,pop,content⟩:=input.text j first
  have src : (rows j).source=s.mem (rowAddress FixedScaleController.directory j) := (entry 0).symm
  have remains : Retained a (NativeParseLevels.doneAt ops done j) s s :=
    fun p _=>⟨rfl,rfl,fun _ _=>rfl⟩
  have tracked:=rowReady (ops j) a top (space U H) FixedScaleController.directory j
    (rowAddress FixedScaleController.directory j) name inv (xs j) (NativeParseLevels.doneAt ops done j)
    s s (rows j) (layer ops T j) layout cap (after.trans bound) placed root lookup health good remains
    (by decide) high entry src comp mode pop content
  rw [scale] at tracked
  exact ⟨_,tracked⟩

private theorem lastRow {R q address : ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
    {xs : List ParseSymbol} {s : NatState} (low : 128≤address) (high : address<q)
    (last : EndRow R address name inv xs s) :
    Terminal R q address name inv xs s.mem := by
  obtain ⟨ids,short,code,rfl,idFit⟩:=last
  refine ⟨low,high,by simpa using short,?_,?_⟩
  · rw [code]
    cases ids with
    | nil => rfl
    | cons h t =>
      simp [NativePublishTerminalParse.codeOf,NativeLiteralSliceEqual.topTag,(idFit h (by simp)).1]
  · intro x hx
    obtain ⟨n,member,rfl⟩:=List.mem_map.mp hx
    obtain ⟨value,small⟩:=idFit _ member
    rw [value]
    exact ⟨small,rfl⟩

theorem solution : NativeMeasuredQueryDirectory.Spec := by
  intro R U H B top name inv ops rows xs done P T s input
  let q:=space U H
  let ta:=NativePublishQueryTerminal.cell (frame U H)
  let tb:=NativePublishTerminalParse.terminal
  let da:=FixedScaleQueryArena.directory U H
  let db:=FixedScaleController.directory
  obtain ⟨_,_,_,_,fl⟩:=sizesAt U H input.scale
  have terminalP : Terminal R q ta name inv (layer ops P H) s.mem :=
    lastRow (by unfold ta NativePublishQueryTerminal.cell;omega)
      (by unfold q space ta NativePublishQueryTerminal.cell;omega) input.queryEnd
  have terminalT : Terminal R q tb name inv (layer ops T H) s.mem :=
    lastRow (by decide) (by change 134<frame U H+32;omega) input.textEnd
  have build (n : ℕ) : ∀j,j+n=H → ∃rs : List Round,rs.length=n ∧
      Directory R q ta tb name inv s.mem (rowAddress da j) (rowAddress db j)
        (layer ops P j) (layer ops T j) rs := by
    induction n with
    | zero =>
      intro j eq
      rw [Nat.add_zero] at eq
      subst j
      exact ⟨[],rfl,terminalP,terminalT⟩
    | succ n ih =>
      intro j eq
      have early : j<H := by omega
      obtain ⟨a,left⟩:=nextPattern R U H j (ops j) name inv (layer ops P j) s input.scale early (input.query j early)
      obtain ⟨b,right⟩:=nextText input j early
      obtain ⟨rs,len,tail⟩:=ih (j+1) (by omega)
      refine ⟨⟨ops j,a,b⟩::rs,by simp [len],left,right,?_⟩
      rw [show rowAddress da (j+1)=rowAddress da j+5 by unfold rowAddress;omega,
          show rowAddress db (j+1)=rowAddress db j+5 by unfold rowAddress;omega] at tail
      exact tail
  exact build H 0 (Nat.zero_add H)

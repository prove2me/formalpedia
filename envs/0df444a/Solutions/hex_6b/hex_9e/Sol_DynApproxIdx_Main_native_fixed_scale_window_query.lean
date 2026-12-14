-- Prove2me | solution 1 for DynApproxIdx.Main.native_fixed_scale_window_query
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:32:22.294047+00:00
-- url     : https://prove2.me/submissions/49ef5d7c-c344-43fa-82ab-f657da04bbb8

import Definitions.hex_04.hex_61.Def_DynApproxIdx_Main_NativeFixedScaleWindowQuery
import Theorems.hex_12.hex_5e.Thm_DynApproxIdx_Main_native_exact_short_window_reporting
import Theorems.hex_e5.hex_b7.Thm_DynApproxIdx_Main_native_emit_buffered_query_answer
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeFixedScaleWindowQuery
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.FixedScaleController (header setAll rowAddress)
open DynApproxIdx.Main.FixedScaleQueryArena (frame limit)
open DynApproxIdx.Main.NativeQueryInputHeader (lengthCell tagCell)
open DynApproxIdx.Main.NativeLiteralSliceEqual (Directory Round RowSource)
open DynApproxIdx.Main.NativeApproximateWindow (answers within)
open DynApproxIdx.Main.NativeEmitQueryBuffer (chosen)
open DynApproxIdx.Main.NativeFragmentEndpoint
open DynApproxIdx.Main.NativeParseInfo
open DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeFragmentSplit DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.SignatureArena (Bin)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private abbrev W:=List ParseSymbol
private theorem storedFrame {m m' : ℕ→ℕ} {p a} (h : stored m p a)
    (f : ∀i,p+10 ≤ i → i<p+19 → m' i=m i) : stored m' p a := by
  intro i hi;have small : i<9 := by simpa [Summary.words] using hi
  exact (f _ (by omega) (by omega)).trans (h i hi)

private theorem treeFrame {R C q p} {measure : Bin→Summary} {s d : NatState} (t : Bin) (whereAt : treeAt R C q measure s.mem p t) (f : ∀j,128≤j → j<q → d.mem j=s.mem j) :
    treeAt R C q measure d.mem p t := by
  induction t generalizing p with
  | tip k id =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,_⟩:=whereAt
    exact ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f _ (by omega) (by omega)),eqc,small,trivial⟩
  | fork deg a b ia ib =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,h1,h2⟩:=whereAt
    refine ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f _ (by omega) (by omega)),eqc,small,?_,?_⟩
    · rw [f (p+5) (by omega) (by omega)];exact ia h1
    · rw [f (p+6) (by omega) (by omega)];exact ib h2


private theorem transRow {R q adr name inv op xs a} {s d:NatState} (ok:RowSource R q adr name inv op xs a s.mem)
    (keep:∀j,128≤j → j<q → d.mem j=s.mem j):RowSource R q adr name inv op xs a d.mem:=by
  refine {ok with entry:=?_,tree:=?_}
  · intro j;have lo:=ok.low;have hi:=ok.endRow;have small:=j.2
    exact (keep _ (by simp [rowAddress];omega) (by simp [rowAddress];omega)).trans (ok.entry j)
  · obtain ⟨row,t,decode⟩:=a;cases t with
    | none=>trivial
    | some t=>exact ⟨treeFrame _ ok.tree.1 keep,ok.tree.2⟩
private theorem transDirectory {R q ta tb name inv} {s d:NatState} (da db:ℕ) (xs ys:W) (rs:List Round)
    (ok:Directory R q ta tb name inv s.mem da db xs ys rs) (keep:∀j,128≤j → j<q → d.mem j=s.mem j):
    Directory R q ta tb name inv d.mem da db xs ys rs:=by
  induction rs generalizing da db xs ys with
  | nil=>
    obtain ⟨a,b⟩:=ok
    exact ⟨{a with stored:=(keep ta a.low a.high).trans a.stored},{b with stored:=(keep tb b.low b.high).trans b.stored}⟩
  | cons h t ih=>exact ⟨transRow ok.1 keep,transRow ok.2.1 keep,ih _ _ _ _ ok.2.2⟩
private theorem fullWindow (k : ℕ) (P T : List ℕ) (κ : QKind) (j : ℕ) :
    j∈windowStarts k P T κ 0 T.length ↔ j∈queryPositions k P T κ := by
  classical
  have full : PMEdits.Main.frag T 0 T.length=T := by simp [PMEdits.Main.frag]
  have bounded : j∈queryPositions k P T κ → j≤T.length := by
    cases κ with
    | oneH | allH =>
      intro h
      have lo : j+P.length≤T.length := h.1
      omega
    | oneE | allE => exact fun h=>h.1
  simp only [windowStarts,Nat.zero_le,and_self,if_true,full,Nat.zero_add,Finset.image_id',occurrenceStarts,
    Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h=>h.2,fun h=>⟨by have := bounded h;omega,h⟩⟩

private theorem fromMembership (k : ℕ) (P T : List ℕ) (κ : QKind) (out : List ℕ)
    (nodup : out.Nodup) (image : ∀j,j∈out ↔ j∈queryPositions k P T κ) :
    AnswerOK k P T (chosen (reportingKind κ) out) κ := by
  classical
  cases κ with
  | allH | allE => exact ⟨nodup,image⟩
  | oneH =>
    cases out with
    | nil =>
      apply Or.inl
      refine ⟨rfl,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro j h
      simpa using (image j).mpr h
    | cons h out => exact Or.inr ⟨h,(image h).mp (List.mem_cons_self),rfl⟩
  | oneE =>
    cases out with
    | nil =>
      apply Or.inl
      refine ⟨rfl,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro j h
      simpa using (image j).mpr h
    | cons h out => exact Or.inr ⟨h,(image h).mp (List.mem_cons_self),rfl⟩

private abbrev Assignment := ℕ×Expr×ℕ
private def evaluate (seq : List Assignment) (s : NatState) : NatState :=
  seq.foldl (fun u x=>u.put x.1 x.2.2) s
private def verified (R : ℕ) : List Assignment→NatState→Prop
  | [],_ => True
  | (r,e,v)::xs,s => e.eval s.mem=v ∧ e.small R s.mem ∧ verified R xs (s.put r v)
private theorem exec {R} (xs : List Assignment) (s : NatState) (ok : verified R xs s) :
    BEval R (setAll (xs.map (fun x=>(x.1,x.2.1)))) s xs.length (evaluate xs s) := by
  induction xs generalizing s with
  | nil => exact .skip _
  | cons x xs ih =>
    obtain ⟨eq,small,tail⟩:=ok
    have fst : BEval R (.set x.1 x.2.1) s 1 (s.put x.1 x.2.2) := by rw [←eq];exact .set small
    change BEval R (.seq (.set x.1 x.2.1) (setAll (xs.map (fun x=>(x.1,x.2.1))))) s (xs.length+1) (evaluate xs (s.put x.1 x.2.2))
    rw [Nat.add_comm]
    exact .seq fst (ih _ tail)
private theorem unassigned {j} (xs : List Assignment) (s : NatState) (no : j∉xs.map Prod.fst) :
    (evaluate xs s).mem j=s.mem j := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have h : j≠x.1 ∧ j∉xs.map Prod.fst := by simpa only [List.map_cons,List.mem_cons,not_or] using no
    change (evaluate xs (s.put x.1 x.2.2)).mem j=s.mem j
    rw [ih _ h.2]
    simp [NatState.put,Function.update_of_ne h.1]

private def expected (U H k m n : ℕ) (κ : QKind) : List Assignment :=
  values.zip [FixedScaleQueryArena.directory U H,FixedScaleController.directory,H,space U H,
    NativePublishQueryTerminal.cell (frame U H),NativePublishTerminalParse.terminal,
    if ShortWindow.canEdit κ then 1 else 0,k,0,m,n] |>.map (fun z=>(z.1.1,z.1.2,z.2))

private theorem dims {R U H k : ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
    {P T : List ℕ} {rows : List Round} {κ : QKind} {s : NatState}
    (ready : Input R U H k name inv P T rows κ s) :
    128 ≤ space U H ∧ space U H+40+(4*k+1)<R ∧
    FixedScaleQueryArena.directory U H<R ∧ 160<R ∧ H<R ∧ P.length<R ∧ T.length<R := by
  obtain ⟨floor,room⟩:=ready.arena
  obtain ⟨hard,pat,txt,_⟩:=ready.sizes
  have huge : 9*U ≤ limit U H := by unfold limit;omega
  have hFit : H ≤ limit U H := by
    have h : H ≤ (96+2*H)*U := (by omega : H ≤ 96+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
    unfold limit NativePermanentEditLayout.inverse NativePermanentEditLayout.start
    omega
  unfold space frame FixedScaleQueryArena.directory
  omega

private theorem prepare {R U H k : ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
    {P T : List ℕ} {rows : List Round} {κ : QKind} {s : NatState}
    (ready : Input R U H k name inv P T rows κ s) :
    ∃ a,BEval R setup s 11 a ∧
      NativeApproximatePath.Anchor a (FixedScaleQueryArena.directory U H) FixedScaleController.directory
        (space U H) (NativePublishQueryTerminal.cell (frame U H)) NativePublishTerminalParse.terminal
        rows.length (ShortWindow.canEdit κ) ∧
      NativeApproximateWindow.Args a k P.length 0 T.length ∧
      a.input=s.input ∧ a.output=s.output ∧ ∀j,128≤j → a.mem j=s.mem j := by
  obtain ⟨floor,room,daFit,big,hFit,pFit,tFit⟩:=dims ready
  obtain ⟨kAt,nAt,hAt⟩:=ready.head
  obtain ⟨mAt,tagAt⟩:=ready.saved
  have frameAt:=ready.frameAt
  have hard:=ready.sizes.1
  have fFit : frame U H < R := by unfold space at room;omega
  have tagFit : 2+κ.code<R := by cases κ <;> simp [QKind.code] <;> omega
  have scale : frame U H/80=limit U H := by unfold frame;omega
  have fits : verified R (expected U H k P.length T.length κ) s := by
    change s.mem 128=k at kAt
    change s.mem 131=T.length at nAt
    change s.mem 133=H at hAt
    change s.mem 155=P.length at mAt
    change s.mem 156=2+κ.code at tagAt
    have div1 : (reg 63/80 : Expr)=.bin .div (reg 63) 80 := rfl
    simp only [expected,values,verified,List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,
      div1,Expr.small,Expr.eval,Op.nat,NatState.put,Function.update,Outside,
      show header=128 from rfl,
      tagCell,lengthCell,NativePublishTerminalParse.terminal,FixedScaleController.directory]
    norm_num [frameAt,kAt,nAt,hAt,mAt,tagAt,space,NativePublishQueryTerminal.cell,FixedScaleQueryArena.directory]
    have frameDiv : (frame U H).div 80=limit U H := scale
    have edDiv : κ.code.div 2=(if ShortWindow.canEdit κ then 1 else 0) := by cases κ <;> decide
    omega
  let a:=evaluate (expected U H k P.length T.length κ) s
  refine ⟨a,exec _ _ fits,?_,?_,rfl,rfl,?_⟩
  · rw [ready.height]
    constructor <;> simp [a,evaluate,expected,values,NatState.put]
  · constructor <;> simp [a,evaluate,expected,values,NatState.put]
  · intro j low
    apply unassigned
    simp [expected,values]
    omega

private theorem correct (k : ℕ) (P T : List ℕ) (κ : QKind) (hard : k<P.length)
    (short : T.length≤P.length+3*k) :
    let out:=answers k P T κ 0 T.length
    out.Nodup ∧ out.length≤4*k+1 ∧ (∀j∈out,j≤T.length) ∧
    AnswerOK k P T (chosen (reportingKind κ) out) κ := by
  intro out
  classical
  have cover : T.length-0≤P.length+3*k := by omega
  obtain ⟨distinct,window⟩:=native_exact_short_window_reporting.2.2 k P T κ 0 T.length hard le_rfl cover
  have truth (j : ℕ) : j∈out ↔ j∈queryPositions k P T κ := by
    change j∈answers k P T κ 0 T.length ↔ _
    rw [←List.mem_toFinset,window,fullWindow]
  have count : (ShortWindow.candidates P.length k 0 T.length).length≤4*k+1 := by
    simp only [ShortWindow.candidates,Nat.zero_add]
    split <;> simp only [List.length_map,List.length_range,List.length_nil] <;> omega
  have bound : out.length≤4*k+1 := (List.length_filter_le _ _).trans count
  have indices (j : ℕ) (hj : j∈out) : j≤T.length := by
    have mem := (truth j).mp hj
    cases κ with
    | oneH | allH =>
      have lo : j+P.length≤T.length := mem.1
      omega
    | oneE | allE => exact mem.1
  exact ⟨distinct,bound,indices,fromMembership k P T κ out distinct truth⟩

private theorem reportFromTag {R : ℕ} (big : 160<R) (κ : QKind)
    (u : NatState) (tag : u.mem tagCell=2+κ.code) :
    (0:Expr).small R u.mem ∧ report.small R u.mem ∧
    report.eval u.mem=(if reportingKind κ then 1 else 0) := by
  have fit : 2+κ.code<R := by cases κ <;> simp [QKind.code] <;> omega
  refine ⟨by change 0<R;omega,⟨⟨by change 156<R;omega,Or.inr (by change 128≤156;decide),tag.trans_lt fit⟩,
    by change 2<R;omega⟩,?_⟩
  change u.mem tagCell%2=_
  rw [tag]
  cases κ <;> decide

private theorem scratchLow (j : ℕ) (low : 128≤j) : j∉NativeApproximatePath.scratch := by
  simp [NativeApproximatePath.scratch,NativePersistentLCE.scratch,NativeLiteralSliceEqual.scratch,
    NativeLiteralSliceEqual.rowCells,NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,
    NativeContextRead.scratch]
  omega

private theorem runNatural : NativeFixedScaleWindowQuery.Natural := by
  intro R U H k name inv P T rows κ s ready
  obtain ⟨floor,room,daFit,big,hFit,pFit,tFit⟩:=dims ready
  obtain ⟨hard,_,_,short⟩:=ready.sizes
  obtain ⟨a,step1,anchor,args,ai,ao,heapA⟩:=prepare ready
  have parse:=transDirectory (s:=s) (d:=a) _ _ _ _ _ ready.parse (fun j low _=>heapA j low)
  let q:=space U H
  let out:=answers k P T κ 0 T.length
  have len : rows.length<R := ready.height.trans_lt hFit
  obtain ⟨i,u,ib,scan,amount,payload,ui,uo,heapU⟩:=native_exact_short_window_reporting.1.1 R q
    (FixedScaleQueryArena.directory U H) FixedScaleController.directory
    (NativePublishQueryTerminal.cell (frame U H)) NativePublishTerminalParse.terminal k 0 T.length name inv
    P T rows κ a floor room daFit big len (by omega) ready.paths hard le_rfl (by omega) parse anchor args
  obtain ⟨_,count,valid,answer⟩:=correct k P T κ hard short
  have count' : out.length≤4*k+1 := count
  have ptr : u.mem 37=q := (heapU 37 (by decide) (Or.inl (by omega))).trans anchor.temp
  have toEmit : NativeEmitQueryBuffer.Input R q out u :=
    ⟨floor,by unfold q;omega,payload,ptr,amount,fun j h=>lt_of_le_of_lt (valid j h) tFit⟩
  have tag : u.mem tagCell=2+κ.code := by
    have low : 128≤tagCell := by decide
    have above : tagCell<space U H+10 := by
      have huge :=ready.arena.1
      unfold tagCell space frame limit
      omega
    exact (heapU tagCell (scratchLow tagCell low) (Or.inl above)).trans
      ((heapA tagCell low).trans ready.saved.2)
  obtain ⟨j,d,jb,output,di,doo,heapD⟩:=native_emit_buffered_query_answer.1 R q out (reportingKind κ) u toEmit
  obtain ⟨zero,reportFit,eq⟩:=reportFromTag big κ u tag
  have choose : BEval R emit u (1+j) d := by
    cases flag : reportingKind κ
    · rw [flag] at output eq
      exact .no ⟨zero,reportFit⟩ (by rw [eq]; exact Nat.le_refl 0) output
    · rw [flag] at output eq
      exact .yes ⟨zero,reportFit⟩ (by rw [eq]; exact Nat.zero_lt_one) output
  have chosenLen : (chosen (reportingKind κ) out).length≤out.length := by
    unfold chosen
    split <;> simp
  refine ⟨11+(i+(1+j)),d,chosen (reportingKind κ) out,?_,.seq step1 (.seq scan choose),answer,
    di.trans (ui.trans ai),?_,?_⟩
  · unfold work
    omega
  · rw [doo,uo,ao]
  · intro l low safe
    exact (heapD _ (by omega) (by omega)).trans ((heapU _ (scratchLow l low) safe).trans (heapA l low))

private theorem enough : NativeFixedScaleWindowQuery.program.room := by
  have emitRoom : emit.room := by
    refine ⟨?_,native_emit_buffered_query_answer.2 true,native_emit_buffered_query_answer.2 false⟩
    dsimp [report,Expr.need] <;> decide
  refine ⟨?_,native_exact_short_window_reporting.1.2,emitRoom⟩
  dsimp [setup,values,setAll,Cmd.room,Expr.need] <;> decide

theorem solution : NativeFixedScaleWindowQuery.Spec := by
  refine ⟨runNatural,enough,?_⟩
  intro σ w U H k name inv P T rows κ s ready wide R η pc c entry code start
  obtain ⟨i,d,out,ib,trace,answer,di,doo,keep⟩:=runNatural _ U H k name inv P T rows κ s ready
  obtain ⟨cost,cb,pcEnd,matched,early,peak⟩:=native_command_link NativeFixedScaleWindowQuery.program
    enough σ w wide s d i trace R η pc c entry code start
  refine ⟨cost,out,cb.trans (Nat.mul_le_mul_left _ ib),answer,pcEnd,
    matched.input.trans (di.trans start.input.symm),matched.output.trans ?_,?_,
    fun i hi=>(early i hi).2.2,peak⟩
  · rw [doo,← start.output];rfl
  · intro l low away
    apply BitVec.eq_of_toNat_eq
    exact (matched.mem l (Or.inr low)).trans ((keep l low away).trans (start.mem l (Or.inr low)).symm)

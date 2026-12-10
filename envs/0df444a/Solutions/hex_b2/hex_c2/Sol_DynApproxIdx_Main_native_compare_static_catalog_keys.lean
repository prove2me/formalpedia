-- Prove2me | solution 1 for DynApproxIdx.Main.native_compare_static_catalog_keys
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:36:50.810023+00:00
-- url     : https://prove2.me/submissions/d08e3123-c6b4-47cf-8ac9-c37b66ae3eca

import Definitions.hex_5e.hex_8f.Def_DynApproxIdx_Main_NativeLexCatalogOrder
import Theorems.hex_c0.hex_80.Thm_DynApproxIdx_Main_native_multi_piece_catalog_comparison
import Theorems.hex_de.hex_30.Thm_DynApproxIdx_Main_native_raw_symbol_at_ordinal
import Theorems.hex_dc.hex_6c.Thm_DynApproxIdx_Main_native_persistent_bounded_lce
import Theorems.hex_db.hex_38.Thm_DynApproxIdx_Main_native_persistent_bounded_lcs
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeNumericFormation NativeRopePrefix NativeLexCatalogOrder
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 3200000

private theorem keep (s : NatState) (p v j : ℕ) (h : j≠p) : (s.put p v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne h]
private theorem atReg {R r v : ℕ} (s : NatState) (lo : r < 64) (fit : v < R) (eq : s.mem r=v) : (reg r).small R s.mem :=
  ⟨.inl lo,eq.trans_lt fit⟩

private theorem copy (R g cursor addr r pos j v : ℕ) (s : NatState)
    (gLo : 128 ≤ g) (gFit : g+12 < R) (cLo : 128 ≤ cursor) (cFit : cursor < R) (aLo : 128 ≤ addr) (aFit : addr+3 < R)
    (dest : j < 12) (column : pos < 3) (regFit : r < 64) (vFit : v < R)
    (rp : s.mem 6=g) (rc : s.mem r=cursor) (read : s.mem cursor=addr) (value : s.mem (addr+pos)=v) :
    BEval R (NativeRopePrefix.put j (copyKey r pos)) s 1 (s.put (g+j) v) := by
  have sub : (Expr.load (reg r)).small R s.mem := by
    refine ⟨atReg s regFit cFit rc,?_,?_⟩
    · change Outside 64 (s.mem r);rw [rc];exact Or.inr cLo
    · change s.mem (s.mem r) < R;rw [rc,read];omega
  have here : (Expr.load (reg r)+.lit pos : Expr).eval s.mem=addr+pos := by
    change s.mem (s.mem r)+pos=addr+pos;rw [rc,read]
  have get : (copyKey r pos).small R s.mem := by
    refine ⟨⟨sub,by change pos < R;omega⟩,?_,?_⟩
    · rw [here];exact Or.inr (by omega)
    · rw [here,value];exact vFit
  have regG : (slot j).small R s.mem := ⟨atReg s (by decide) (by omega) rp,by change j < R;omega⟩
  have destEq : (slot j).eval s.mem=g+j := by change s.mem 6+j=g+j;rw [rp]
  have valEq : (copyKey r pos).eval s.mem=v := by change s.mem ((Expr.load (reg r)+.lit pos : Expr).eval s.mem)=v; rw [here,value]
  have mapped : Outside 64 ((slot j).eval s.mem) := by rw [destEq];exact Or.inr (by omega)
  unfold NativeRopePrefix.put
  rw [←destEq,←valEq]
  exact .store regG mapped get

private theorem keyTest (p s : List ℕ) :
    (TerminalPrefixSearch.keyCmp p s = .lt ↔ s.take p.length < p) ∧
    (TerminalPrefixSearch.keyCmp p s = .eq ↔ s.take p.length = p) ∧
    (TerminalPrefixSearch.keyCmp p s = .gt ↔ p < s.take p.length) := by
  induction p generalizing s with
  | nil => simp [TerminalPrefixSearch.keyCmp,GreedyPrefix.strip]
  | cons x xs ih =>
    cases s with
    | nil => simp [TerminalPrefixSearch.keyCmp,GreedyPrefix.strip]
    | cons y ys =>
      by_cases h : x=y
      · subst y
        simpa [TerminalPrefixSearch.keyCmp,GreedyPrefix.strip,List.cons_lt_cons_iff] using ih ys
      · simp [TerminalPrefixSearch.keyCmp,GreedyPrefix.strip,h,Ne.symm h,List.cons_lt_cons_iff,Nat.compare_eq_lt,Nat.compare_eq_gt]

private theorem lexCons (x y : ℕ) (u v : List ℕ) : (x::u) ≤ y::v ↔ x < y ∨ x=y ∧ u ≤ v := by
  rw [le_iff_lt_or_eq,List.cons_lt_cons_iff,List.cons.injEq,le_iff_lt_or_eq];tauto

private theorem trim (u v : List ℕ) : u ≤ v.take u.length ↔ u ≤ v := by
  induction u generalizing v with
  | nil =>
    have h : ([] : List ℕ) ≤ v := by cases v with | nil => exact le_rfl | cons a v => exact le_of_lt List.Lex.nil
    simp [h]
  | cons x xs ih =>
    cases v with
    | nil => rfl
    | cons y ys =>
      simp only [List.length_cons,List.take_succ_cons,lexCons,ih]

private theorem comparison (u v : List ℕ) : NativeAnchorKeyCompare.testKey false u v=true ↔ u ≤ v := by
  obtain ⟨neg,eq,pos⟩:=keyTest u v
  rw [←trim]
  unfold NativeAnchorKeyCompare.testKey
  cases h : TerminalPrefixSearch.keyCmp u v with
  | lt => simp [(neg.mp h).not_ge]
  | eq => simp [eq.mp h]
  | gt => simp [(pos.mp h).le]

private theorem loadKeys (back : Bool) (R g l r : ℕ) (x y : Key) (s : NatState) (data : Input back R g l r x y s) :
    ∃ d,BEval R setup s 5 d ∧ Prepared back g x y s d := by
    obtain ⟨safe,r6,r60,r61,lp,rp,xs,ys,xf,yf⟩:=data
    obtain ⟨gl,gR,ll,lR,rl,rR,xl,xR,yl,yR,hL,hR,offsets⟩:=safe
    let a:=s.put g x.vector
    let b:=a.put (g+1) x.slices.length
    let c:=b.put (g+2) y.vector
    let e:=c.put (g+3) y.slices.length
    let d:=e.put (g+11) (x.text back).length
    have g0 : g∈writes g := by simp [writes]
    have g1 : g+1∈writes g := by simp [writes]
    have g2 : g+2∈writes g := by simp [writes]
    have g3 : g+3∈writes g := by simp [writes]
    have g11 : g+11∈writes g := by simp [writes]
    have no (j p : ℕ) (h : j∉writes g) (m : p∈writes g) : j≠p := fun eq=>h (eq.symm ▸ m)
    have af (j : ℕ) (h : j∉writes g) : a.mem j=s.mem j := keep _ _ _ _ (no j _ h g0)
    have bf (j : ℕ) (h : j∉writes g) : b.mem j=s.mem j := (keep _ _ _ _ (no j _ h g1)).trans (af j h)
    have cf (j : ℕ) (h : j∉writes g) : c.mem j=s.mem j := (keep _ _ _ _ (no j _ h g2)).trans (bf j h)
    have ef (j : ℕ) (h : j∉writes g) : e.mem j=s.mem j := (keep _ _ _ _ (no j _ h g3)).trans (cf j h)
    have off6 : 6∉writes g := by simp [writes];omega
    have off60 : 60∉writes g := by simp [writes];omega
    have off61 : 61∉writes g := by simp [writes];omega
    have fit0 : x.vector < R := xf _ (by simp [Key.words])
    have fit1 : x.slices.length < R := xf _ (by simp [Key.words])
    have fit2 : y.vector < R := yf _ (by simp [Key.words])
    have fit3 : y.slices.length < R := yf _ (by simp [Key.words])
    have fit11 : (x.text back).length < R := xf _ (by simp [Key.words])
    have x0 : s.mem (x.descriptor+0)=x.vector := xs 0 (by change 0 < 3;decide)
    have x1 : s.mem (x.descriptor+1)=x.slices.length := xs 1 (by change 1 < 3;decide)
    have y0 : s.mem (y.descriptor+0)=y.vector := ys 0 (by change 0 < 3;decide)
    have y1 : s.mem (y.descriptor+1)=y.slices.length := ys 1 (by change 1 < 3;decide)
    have x2 : s.mem (x.descriptor+2)=(x.text back).length := xs 2 (by change 2 < 3;decide)
    have t0 : BEval R (NativeRopePrefix.put 0 (copyKey 60 0)) s 1 a := copy _ _ _ _ _ _ _ _ s gl gR ll lR xl xR
      (by decide) (by decide) (by decide) fit0 r6 r60 lp x0
    have t1 : BEval R (NativeRopePrefix.put 1 (copyKey 60 1)) a 1 b := copy _ _ _ _ _ _ _ _ a gl gR ll lR xl xR
      (by decide) (by decide) (by decide) fit1 ((af _ off6).trans r6) ((af _ off60).trans r60) ((af _ hL).trans lp) ((af _ (offsets 1 (by decide)).1).trans x1)
    have t2 : BEval R (NativeRopePrefix.put 2 (copyKey 61 0)) b 1 c := copy _ _ _ _ _ _ _ _ b gl gR rl rR yl yR
      (by decide) (by decide) (by decide) fit2 ((bf _ off6).trans r6) ((bf _ off61).trans r61) ((bf _ hR).trans rp) ((bf _ (offsets 0 (by decide)).2).trans y0)
    have t3 : BEval R (NativeRopePrefix.put 3 (copyKey 61 1)) c 1 e := copy _ _ _ _ _ _ _ _ c gl gR rl rR yl yR
      (by decide) (by decide) (by decide) fit3 ((cf _ off6).trans r6) ((cf _ off61).trans r61) ((cf _ hR).trans rp) ((cf _ (offsets 1 (by decide)).2).trans y1)
    have t4 : BEval R (NativeRopePrefix.put 11 (copyKey 60 2)) e 1 d := copy _ _ _ _ _ _ _ _ e gl gR ll lR xl xR
      (by decide) (by decide) (by decide) fit11 ((ef _ off6).trans r6) ((ef _ off60).trans r60) ((ef _ hL).trans lp) ((ef _ (offsets 2 (by decide)).1).trans x2)
    refine ⟨d,.seq t0 (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.skip _))))),?_,?_,?_,?_,?_,rfl,rfl,?_⟩
    · rw [show g+0=g by omega,keep e (g+11) _ g (by omega),keep c (g+3) _ g (by omega),keep b (g+2) _ g (by omega),keep a (g+1) _ g (by omega)]
      simp [a,NatState.put]
    · rw [keep e (g+11) _ (g+1) (by omega),keep c (g+3) _ (g+1) (by omega),keep b (g+2) _ (g+1) (by omega)];simp [b,NatState.put]
    · rw [keep e (g+11) _ (g+2) (by omega),keep c (g+3) _ (g+2) (by omega)];simp [c,NatState.put]
    · rw [keep e (g+11) _ (g+3) (by omega)];simp [e,NatState.put]
    · simp [d,NatState.put]
    · exact fun j h=>(keep _ _ _ _ (no j _ h g11)).trans (ef j h)

private theorem setupRoom : setup.room := by dsimp [setup,NativeRopePrefix.put,slot,copyKey,cmds,Cmd.room,Expr.need];decide

open CatalogComparisonTrace NativeLiteralSliceEqual NativeCatalogSlice NativeAnchorKeyCompare SignatureArena NativeCatalogProbes
open NativeFragmentSplit NativeFragmentEndpoint NativeParseInfo NativeContextRead FixedScaleController

private theorem regFrame {R B top m m' p} (a : Bin) (ok : placed B R top m p a)
    (heap : ∀j,128≤j → j<top → m' j=m j) : placed B R top m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,cap,vals,fit⟩:=ok
    refine ⟨lo,cap,?_,fit⟩
    intro i;rw [heap _ (by omega) (by have hi:=i.isLt;omega),heap (p+5) (by omega) (by omega),heap (p+6) (by omega) (by omega)];exact vals i
  | fork ar a b ia ib =>
    obtain ⟨lo,cap,vals,ha,hb⟩:=ok
    have hl := heap (p+5) (by omega) (by omega)
    have hr := heap (p+6) (by omega) (by omega)
    refine ⟨lo,cap,?_,?_,?_⟩
    · intro i;rw [heap _ (by omega) (by have hi:=i.isLt;omega),hl,hr];exact vals i
    · rw [hl];exact ia ha
    · rw [hr];exact ib hb
private theorem transfer {R q:ℕ} {a:Document} {m m':ℕ→ℕ} (rep:Source R q a m) (frame:∀j,128 ≤ j → j<q → m' j=m j):Source R q a m':=by
  obtain ⟨rt,low,hi,tp,ln,small,inv,tree⟩:=rep
  refine ⟨rt,low,hi,tp,ln,small,?_,?_⟩
  · intro j x had
    have idx:j<a.names.length:=(List.getElem?_eq_some_iff.mp had).choose
    exact (frame _ (by omega) (by omega)).trans (inv j x had)
  · intro nonempty;obtain ⟨t,sz,spell,placed⟩:=tree nonempty
    exact ⟨t,sz,spell,regFrame t placed (fun j lo up=>frame j lo (up.trans_le tp))⟩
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
private theorem wholeRoom (back strict:Bool):(NativeRopePrefix.run back strict).room:=by
  have raw:=native_raw_symbol_at_ordinal.2.2
  have fwd:=native_persistent_bounded_lce.1.2
  have rev:=native_persistent_bounded_lcs.1.2
  have prob:(probe back strict).room:=by
    cases back <;>cases strict <;>
      dsimp only [probe,loadPair,prefixCmp,NativeAnchorKeyCompare.finish,decideLetters,readRaw,ix,NativeAnchorKeyCompare.field,cmds,Bool.false_eq_true,if_false,if_true,Cmd.room,Expr.need] <;>
        (repeat' first | exact raw | exact fwd | exact rev | apply And.intro | exact True.intro | decide)
  have pick:(checkPair back strict).room:=by
    dsimp only [checkPair,selectPair,consume,NativeRopePrefix.advance,stop,NativeRopePrefix.put,value,slot,NativeAnchorKeyCompare.field,cmds,Cmd.room,Expr.need]
    repeat' first | exact prob | apply And.intro | exact True.intro | decide
  cases strict <;>
    dsimp only [NativeRopePrefix.run,NativeRopePrefix.init,iterate,stop,NativeRopePrefix.put,value,slot,cmds,Cmd.room,Expr.need,Bool.false_eq_true,if_false,if_true] <;>
      (repeat' first | exact pick | apply And.intro | exact True.intro | decide)

private theorem transportKey {back R q base xs} {s d : NatState} (ok : Catalog back R q base xs s.mem)
    (keep : ∀j,128 ≤ j → j < q → d.mem j=s.mem j) : Catalog back R q base xs d.mem := by
  refine {ok with record:=?_,text:=?_}
  · intro i x mem j hi
    have bound := (List.getElem?_eq_some_iff.mp mem).choose
    exact (keep _ (by have a:=ok.low;omega) (by have a:=ok.extent;omega)).trans (ok.record i x mem j hi)
  · exact fun x hx=>transfer (ok.text x hx) keep

theorem solution : NativeLexCatalogOrder.Spec := by
  refine ⟨loadKeys,setupRoom,comparison,?_,fun back=>⟨setupRoom,wholeRoom back false⟩⟩
  intro back σ g h q l r bound depth name inv x y s inputs ws
  obtain ⟨u,prep,pa,pn,ka,kn,len,ui,uo,frame⟩:=loadKeys back (cap σ) g l r x y s inputs
  obtain ⟨lo,work,header,hCap,apart,r31,r18,r37,dFit,lKey,rKey,desc⟩:=ws
  have gf := inputs.1.2.1
  have yes (j : ℕ) (p : j < g) : u.mem j=s.mem j := frame j (by simp [writes];omega)
  have low (j : ℕ) (_ : 128 ≤ j) (p : j < q) : u.mem j=s.mem j := yes j (by omega)
  have dx := transportKey lKey low
  have dy := transportKey rKey low
  have details (a : Slice) (ha : a∈x.slices) (b : Slice) (hb : b∈y.slices) :
      ∃rs : List Round,rs.length=depth ∧ Directory (cap σ) q a.tag b.tag name inv u.mem a.directory b.directory
        (a.doc.word.map ParseSymbol.letter) (b.doc.word.map ParseSymbol.letter) rs ∧
        ∀j ≤ a.size,∀k ≤ b.size,NativeCatalogProbes.work a b j k rs+12 ≤ bound := by
    obtain ⟨rs,n,dir,time⟩:=desc a ha b hb
    exact ⟨rs,n,transDirectory _ _ _ _ _ dir low,time⟩
  have total : (x.text back).length < cap σ := inputs.2.2.2.2.2.2.2.2.1 _ (by simp [Key.words])
  have compared := native_multi_piece_catalog_comparison back false x.slices y.slices g h q σ x.vector y.vector bound depth name inv u lo work
    (by omega) header hCap apart ((yes _ (by omega)).trans r31) ((yes _ (by omega)).trans r18) ((yes _ (by omega)).trans r37)
    dFit dx dy details ((yes _ (by omega)).trans inputs.2.1) pa pn ka kn len total
  obtain ⟨n,d,run,cost,lcp,bit,di,doo,after,_,_⟩:=compared
  have bitEq : NativeAnchorKeyCompare.testKey false (x.text back) (y.text back)=decide (x.text back ≤ y.text back) := by
    by_cases h : x.text back ≤ y.text back
    · rw [(comparison _ _).mpr h];simp [h]
    · have h2 : NativeAnchorKeyCompare.testKey false (x.text back) (y.text back)≠true := fun a=>h ((comparison _ _).mp a)
      simp [Bool.eq_false_iff.mpr h2,h]
  change d.mem 22=(if NativeAnchorKeyCompare.testKey false (x.text back) (y.text back) then 1 else 0) at bit
  rw [bitEq] at bit
  simp only [decide_eq_true_eq] at bit
  exact ⟨5+n,d,by omega,.seq prep run,bit,lcp,di.trans ui,doo.trans uo,fun j a b=>(after j a).trans (frame j b)⟩

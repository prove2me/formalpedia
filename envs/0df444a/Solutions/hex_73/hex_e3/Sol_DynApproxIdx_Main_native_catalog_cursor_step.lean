-- Prove2me | solution 1 for DynApproxIdx.Main.native_catalog_cursor_step
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T07:57:33.549942+00:00
-- url     : https://prove2.me/submissions/7ce52363-f993-4b34-ab9c-5afb52b11170

import Definitions.hex_44.hex_3a.Def_DynApproxIdx_Main_NativeRopePrefix
import Definitions.hex_53.hex_ff.Def_DynApproxIdx_Main_NativeCatalogProbes
import Theorems.hex_08.hex_55.Thm_DynApproxIdx_Main_native_anchor_prefix_key_comparison
import Theorems.hex_2a.hex_4b.Thm_DynApproxIdx_Main_native_prepare_catalog_slice_pair
import Definitions.hex_e0.hex_b9.Def_DynApproxIdx_Main_NativeAnchorKeyCompare
import Theorems.hex_dc.hex_6c.Thm_DynApproxIdx_Main_native_persistent_bounded_lce
import Theorems.hex_db.hex_38.Thm_DynApproxIdx_Main_native_persistent_bounded_lcs
import Theorems.hex_de.hex_30.Thm_DynApproxIdx_Main_native_raw_symbol_at_ordinal
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeAnchorKeyCompare DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeOrderedLookup DynApproxIdx.Main.NumericParsePass DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.NativeLiteralSliceEqual
open RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeCatalogSlice DynApproxIdx.Main.NativeCatalogProbes DynApproxIdx.Main.NativeFragmentSplit DynApproxIdx.Main.NativeFragmentEndpoint DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeParseInfo DynApproxIdx.Main.FixedScaleController
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeRopePrefix

set_option maxHeartbeats 1500000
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
private theorem cutView (back:Bool) (x:Slice) (u:ℕ) (valid:endpoint back x.doc.word.length x.start x.size) (le:u ≤ x.size):
    (oriented back x.doc.word (position back x.start u)).take (x.size-u)=(NativeCatalogSlice.view back x).drop u ∧
    endpoint back x.doc.word.length (position back x.start u) (x.size-u):=by
  cases back
  · simp only [position,oriented,NativeCatalogSlice.view,endpoint,Bool.false_eq_true,if_false] at *
    rw [List.drop_take,List.drop_drop]
    exact ⟨rfl,by omega⟩
  · simp only [position,oriented,NativeCatalogSlice.view,endpoint,if_true] at *
    rw [List.drop_take,List.drop_reverse,List.length_take,Nat.min_eq_left valid.2,List.take_take,Nat.min_eq_left (Nat.sub_le ..)]
    exact ⟨rfl,by omega,by omega⟩
private theorem probeLengths (back strict:Bool) (x y:Slice) (u v a b h q σ:ℕ) (rs:List Round)
    (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (s:NatState) (pA:128 ≤ a) (pB:128 ≤ b) (pH:128 ≤ h)
    (af:a+5<cap σ) (bf:b+5<cap σ) (hf:h+5<cap σ) (ql:128 ≤ q) (headroom:q+19 ≤ h)
    (disA:a+5<h ∨ h+5<a) (disB:b+5<h ∨ h+5<b)
    (sA:s.mem 26=a) (sB:s.mem 30=b) (sH:s.mem 31=h) (su:s.mem 24=u) (sv:s.mem 25=v)
    (dep:s.mem 18=rs.length) (scratchptr:s.mem 37=q) (size:rs.length<cap σ)
    (da:atSlice s.mem a x) (db:atSlice s.mem b y) (fa:∀i∈words x,i<cap σ) (fb:∀i∈words y,i<cap σ)
    (hx:endpoint back x.doc.word.length x.start x.size) (hy:endpoint back y.doc.word.length y.start y.size) (hu:u ≤ x.size) (hv:v ≤ y.size)
    (A:Source (cap σ) q x.doc s.mem) (B:Source (cap σ) q y.doc s.mem)
    (directory:Directory (cap σ) q x.tag y.tag name inv s.mem x.directory y.directory (x.doc.word.map ParseSymbol.letter) (y.doc.word.map ParseSymbol.letter) rs):
    let pa:=(NativeCatalogSlice.view back x).drop u
    let kb:=(NativeCatalogSlice.view back y).drop v
    ∃n t,BEval (cap σ) (probe back strict) s n t ∧ n ≤ NativeCatalogProbes.work x y u v rs ∧
      t.mem 23=lcp pa kb ∧ t.mem 22=(if testKey strict pa kb then 1 else 0) ∧ t.input=s.input ∧ t.output=s.output ∧
      (∀j,j∉NativeCatalogProbes.scratch → (j<h ∨ h+6 ≤ j) → (j<q+10 ∨ q+19 ≤ j) → t.mem j=s.mem j) ∧
      t.mem (h+0)=x.size-u ∧ t.mem (h+1)=y.size-v := by
  intro pa kb
  obtain ⟨z,setup_,d1,d2,t1,t2,left,right,lens,header,zin,zout,frame,_⟩:=native_prepare_catalog_slice_pair back x y a b h u v σ s pA pB pH af bf hf disA disB sA sB sH su sv da db fa fb hu hv
  have large (j:ℕ) (ge:128 ≤ j) (low:j<q):z.mem j=s.mem j:=by
    apply frame _ _ (Or.inl (by omega))
    simp [NativeCatalogSlice.scratch];omega
  have keep (j:ℕ) (lo:j=18 ∨ j=31 ∨ j=37):z.mem j=s.mem j:=by
    apply frame _ _ (Or.inl (by omega));rcases lo with rfl|rfl|rfl <;>decide
  have args:NativePersistentLCE.Inputs z x.directory y.directory q x.tag y.tag rs.length (position back x.start u) (position back y.start v) (min (x.size-u) (y.size-v)):=
    ⟨d1,d2,(keep _ (by decide)).trans dep,(keep _ (by decide)).trans scratchptr,t1,t2,left,right,lens⟩
  obtain ⟨vx,ex⟩:=cutView back x u hx hu
  obtain ⟨vy,ey⟩:=cutView back y v hy hv
  have dir:=transDirectory (d:=z) _ _ _ _ _ directory large
  obtain ⟨k,t,run_,kt,t22,t23,tin,tout,away,_⟩:=native_anchor_prefix_key_comparison back strict x.doc y.doc σ q h _ _ x.directory y.directory x.tag y.tag _ _ name inv rs z ql (by omega) pH hf
    (fun j hj=>Or.inr (by omega)) (fa _ (by simp [NativeCatalogSlice.words])) (fb _ (by simp [NativeCatalogSlice.words])) size args ((keep _ (by decide)).trans sH) header
    (transfer A large) (transfer B large) ex ey dir
  rw [vx,vy] at t22 t23
  have path:BEval (cap σ) (probe back strict) s (15+k) t:=.seq setup_ run_
  refine ⟨15+k,t,path,by unfold NativeCatalogProbes.work;omega,t23,t22,tin.trans zin,tout.trans zout,?_,?_⟩
  · intro j keep_ h1 h2
    simp only [NativeCatalogProbes.scratch,Finset.mem_union,not_or,List.mem_toFinset] at keep_
    exact (away _ keep_.1.2 keep_.2 h2).trans (frame _ keep_.1.1 h1)
  · have high (i:ℕ) (lo:128 ≤ i):i∉NativePersistentLCE.scratch:=by
      simp [NativePersistentLCE.scratch,NativeLiteralSliceEqual.scratch,NativeLiteralSliceEqual.rowCells,NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch];omega
    have retain (i:ℕ) (lo:128 ≤ i) (hi:q+19 ≤ i):t.mem i=z.mem i:=away i (high i lo) (by simp;omega) (Or.inr hi)
    exact ⟨(retain _ (by omega) (by omega)).trans header.1,(retain _ (by omega) (by omega)).trans header.2.1⟩
private abbrev Value (R:ℕ) (s:NatState) (e:Expr) (x:ℕ):=e.eval s.mem=x ∧ e.small R s.mem
private theorem vreg {R:ℕ} (s:NatState) (r v:ℕ) (small:r<64) (eq:s.mem r=v) (fit:v<R):Value R s (reg r) v:=⟨eq,Or.inl small,eq ▸ fit⟩
private theorem vlit {R:ℕ} (s:NatState) (v:ℕ) (fit:v<R):Value R s (.lit v) v:=⟨rfl,fit⟩
private theorem vbin {R:ℕ} {s:NatState} (op:RangeTree.RAM.Op) {e f:Expr} {x y:ℕ} (h:Value R s e x) (g:Value R s f y):Value R s (.bin op e f) (op.nat x y):=by
  exact ⟨by change op.nat (e.eval s.mem) (f.eval s.mem)=_;rw [h.1,g.1],h.2,g.2⟩
private theorem slotVal {R g:ℕ} {w:Work} {s:NatState} (st:Stored g s w) (gFit:g<R) (j:ℕ) (jFit:j<R):
    Value R s (slot j) (g+j):=vbin .add (vreg s 6 g (by decide) st.1 gFit) (vlit s j jFit)
private theorem get {R g:ℕ} {w:Work} {s:NatState} (st:Stored g s w) (lo:128 ≤ g) (gFit:g<R) (j:ℕ) (small:j<12) (fit:w.mem j<R):
    Value R s (value j) (w.mem j):=by
  have addr:=slotVal st gFit j (by omega)
  have val:s.mem ((slot j).eval s.mem)=w.mem j:=by rw [addr.1];exact st.2 j small
  exact ⟨val,addr.2,Or.inr (addr.1 ▸ (by omega)),val ▸ fit⟩
private def Guard (g:ℕ) (s t:NatState):Prop:=
  t.input=s.input ∧ t.output=s.output ∧ ∀j,j<g ∨ g+12 ≤ j → t.mem j=s.mem j
private theorem Guard.refl (g:ℕ) (s:NatState):Guard g s s:=⟨rfl,rfl,by simp⟩
private theorem Guard.trans {g:ℕ} {s t u:NatState} (a:Guard g s t) (b:Guard g t u):Guard g s u:=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,fun j h=>(b.2.2 _ h).trans (a.2.2 _ h)⟩
private theorem write {R g:ℕ} {w:Work} {s:NatState} (st:Stored g s w) (lo:128 ≤ g) (gFit:g<R) (j:ℕ) (small:j<12)
    {e:Expr} {x:ℕ} (v:Value R s e x):
    let t:=s.put (g+j) x
    BEval R (NativeRopePrefix.put j e) s 1 t ∧ Stored g t (w.write j x) ∧ Guard g s t:=by
  intro t
  have addr:=slotVal st gFit j (by omega)
  have run_:BEval R (NativeRopePrefix.put j e) s 1 t:=by
    change BEval _ _ _ _ (s.put (g+j) x);rw [←addr.1,←v.1]
    exact .store addr.2 (Or.inr (addr.1 ▸ (by omega))) v.2
  have away (i:ℕ) (ne:i≠g+j):t.mem i=s.mem i:=by simp [t,NatState.put,Function.update_of_ne ne]
  refine ⟨run_,⟨(away _ (by omega)).trans st.1,?_⟩,rfl,rfl,fun _ h=>away _ (by omega)⟩
  intro i hi
  by_cases eq:i=j
  · subst i;simp [t,Work.write,NatState.put]
  · simpa [Work.write,Function.update_of_ne eq] using (away (g+i) (by omega)).trans (st.2 i hi)
private theorem sourceWord {R p j n:ℕ} {s:NatState} (base:s.mem 31=p) (big:128 ≤ p) (pr:p<R) (jr:j<R) (stored:s.mem (p+j)=n) (fit:n<R):
    Value R s (NativeAnchorKeyCompare.field j) n:=by
  have addr:Value R s (reg 31+.lit j) (p+j):=vbin .add (vreg s 31 _ (by decide) base pr) (vlit s j jr)
  have val:s.mem ((reg 31+.lit j:Expr).eval s.mem)=n:=by rw [addr.1];exact stored
  exact ⟨val,addr.2,Or.inr (addr.1 ▸ (by omega)),val ▸ fit⟩
private theorem stopRun {R g n:ℕ} {s:NatState} {w:Work} {e:Expr} (st:Stored g s w) (lo:128 ≤ g) (gt:g<R)
    (val:∀t,Guard g s t → Value R t e n):
    ∃t,BEval R (NativeRopePrefix.stop e) s 2 t ∧ Stored g t (w.stop n) ∧ Guard g s t:=by
  obtain ⟨one,st',fr⟩:=write st lo gt 9 (by decide) (vlit s 0 (by omega))
  obtain ⟨two,after,fs⟩:=write st' lo gt 10 (by decide) (val _ fr)
  exact ⟨_,.seq one (.seq two (.skip _)),after,fr.trans fs⟩
private theorem advanceRun {R g h len d pos off idx:ℕ} {s:NatState} {w:Work}
    (st:Stored g s w) (lo:128 ≤ g) (gt:g<R) (hb:128 ≤ h) (hf:h<R)
    (ph:s.mem 31=h) (entry:s.mem (h+idx)=len) (regD:s.mem 23=d)
    (position:pos<12) (offset:off<12) (header:idx<2)
    (pf:w.mem pos<R) (of_:w.mem off<R) (lf:len<R) (df:d<R):
    ∃n t,BEval R (advance pos off idx) s n t ∧ n ≤ 3 ∧ Stored g t (w.advance pos off len d) ∧ Guard g s t:=by
  have l:=sourceWord ph hb hf (by omega : idx<R) entry lf
  have val:=vreg s 23 d (by decide) regD df
  by_cases cut:d<len
  · have offVal:=get st lo gt off offset of_
    obtain ⟨a,sta,fr⟩:=write st lo gt off offset (vbin .add offVal val)
    exact ⟨2,_,.yes ⟨val.2,l.2⟩ (by rw [val.1,l.1];exact cut) a,by decide,by simpa [Work.advance,cut,Op.nat] using sta,fr⟩
  · obtain ⟨a,sta,fa⟩:=write st lo gt pos position (vbin .add (get st lo gt pos position pf) (vlit s 1 (by omega)))
    obtain ⟨b,stb,fb⟩:=write sta lo gt off offset (vlit _ 0 (by omega))
    exact ⟨3,_,.no ⟨val.2,l.2⟩ (by rw [val.1,l.1];omega) (.seq a (.seq b (.skip _))),le_rfl,by simpa [Work.advance,cut,Op.nat] using stb,fa.trans fb⟩
private theorem decision {R g h dx dy d bit:ℕ} {s:NatState} {w:Work} (st:Stored g s w) (fit:bounded R w)
    (lo:128 ≤ g) (gt:g<R) (hb:128 ≤ h) (hf:h<R) (apart:g+12 ≤ h ∨ h+6 ≤ g)
    (ph:s.mem 31=h) (left:s.mem (h+0)=dx) (right:s.mem (h+1)=dy) (regD:s.mem 23=d) (regB:s.mem 22=bit)
    (xl:dx<R) (yl:dy<R) (df:d<R) (bf:bit<R):
    let action:=Cmd.seq (put 8 (value 8+reg 23)) (.seq (.ifLt (reg 23) (.bin .min (NativeAnchorKeyCompare.field 0) (NativeAnchorKeyCompare.field 1))
      (stop (reg 22)) (cmds [advance 4 5 0,advance 6 7 1])) .skip)
    ∃ n t,BEval R action s n t ∧ n ≤ 8 ∧ Stored g t (w.next dx dy d bit) ∧ Guard g s t:=by
  intro action
  let z:=w.write 8 (w.mem 8+d)
  let a:=s.put (g+8) (w.mem 8+d)
  obtain ⟨first,zstate,f⟩:=write st lo gt 8 (by decide) (vbin .add (get st lo gt 8 (by decide) (fit _ (by decide))) (vreg s 23 d (by decide) regD df))
  change Stored g a z at zstate
  change Guard g s a at f
  change BEval _ _ _ _ a at first
  have a31:a.mem 31=h:=(f.2.2 _ (Or.inl (by omega))).trans ph
  have a23:a.mem 23=d:=(f.2.2 _ (Or.inl (by omega))).trans regD
  have a0:a.mem (h+0)=dx:=(f.2.2 _ (by omega)).trans left
  have a1:a.mem (h+1)=dy:=(f.2.2 _ (by omega)).trans right
  have cmp:=vbin .min (sourceWord a31 hb hf (by omega : 0<R) a0 xl) (sourceWord a31 hb hf (by omega : 1<R) a1 yl)
  have dv:=vreg a 23 d (by decide) a23 df
  by_cases cut:d < min dx dy
  · obtain ⟨u,last,end_,after⟩:=stopRun (e:=reg 22) zstate lo gt (fun t fr=>vreg t 22 bit (by decide) (((f.trans fr).2.2 _ (Or.inl (by omega))).trans regB) bf)
    have check:BEval R (.ifLt (reg 23) (.bin .min (NativeAnchorKeyCompare.field 0) (NativeAnchorKeyCompare.field 1))
      (stop (reg 22)) (cmds [advance 4 5 0,advance 6 7 1])) a 3 u:=.yes ⟨dv.2,cmp.2⟩ (by change d < min dx dy at cut;rw [dv.1,cmp.1];exact cut) last
    exact ⟨4,u,.seq first (.seq check (.skip _)),by decide,by simpa [Work.next,cut,Op.nat] using end_,f.trans after⟩
  · have zsmall (j:ℕ) (hj:j<8):z.mem j<R:=by simpa [z,Work.write,Function.update_of_ne (by omega : j≠8)] using fit j (by omega)
    obtain ⟨m,u,aa,mt,mid,fr⟩:=advanceRun (pos:=4) (off:=5) (idx:=0) zstate lo gt hb hf a31 a0 a23 (by decide) (by decide) (by decide) (zsmall 4 (by decide)) (zsmall 5 (by decide)) xl df
    let midW:=z.advance 4 5 dx d
    have rightFit (j:ℕ) (hj:j=6 ∨ j=7):midW.mem j<R:=by
      rcases hj with rfl|rfl <;>simp [midW,Work.advance,Work.write] <;>split <;>simpa [z,Work.write] using fit _ (by decide)
    obtain ⟨k,v,bb,kt,end_,fs⟩:=advanceRun (pos:=6) (off:=7) (idx:=1) mid lo gt hb hf
      ((fr.2.2 _ (Or.inl (by omega))).trans a31) ((fr.2.2 _ (by omega)).trans a1) ((fr.2.2 _ (Or.inl (by omega))).trans a23)
      (by decide) (by decide) (by decide) (rightFit 6 (by decide)) (rightFit 7 (by decide)) yl df
    have check:=Executes.no (a:=reg 23) (b:=.bin .min (NativeAnchorKeyCompare.field 0) (NativeAnchorKeyCompare.field 1)) (x:=stop (reg 22))
      (y:=cmds [advance 4 5 0,advance 6 7 1]) ⟨dv.2,cmp.2⟩ (by rw [dv.1,cmp.1];exact Nat.le_of_not_gt cut) (.seq aa (.seq bb (.skip _)))
    exact ⟨_,v,.seq first (.seq check (.skip _)),by omega,by simpa [Work.next,cut,Op.nat] using end_,f.trans (fr.trans fs)⟩
private def Handles (s t:NatState):Prop:=
  ∀i,i∉([24,25,26,30]:List ℕ) → t.mem i=s.mem i
private theorem Handles.set {s t:NatState} (f:Handles s t) (r v:ℕ) (ok:r∈([24,25,26,30]:List ℕ)):Handles s (t.put r v):=by
  intro i hi
  have ne:i≠r:=fun eq=>hi (eq ▸ ok)
  simpa [NatState.put,Function.update_of_ne ne] using f i hi
private theorem initSelect {R g:ℕ} {s:NatState} {w:Work} (st:Stored g s w) (lo:128 ≤ g) (gt:g<R) (fit:bounded R w):
    ∃t,BEval R selectPair s 4 t ∧ Stored g t w ∧ t.mem 26=w.mem 0+6*w.mem 4 ∧ t.mem 30=w.mem 2+6*w.mem 6 ∧
      t.mem 24=w.mem 5 ∧ t.mem 25=w.mem 7 ∧ Handles s t ∧ t.input=s.input ∧ t.output=s.output:=by
  have keep {u:NatState} (f:Handles s u):Stored g u w:=
    ⟨(f _ (by decide)).trans st.1,fun j hj=>(f _ (by simp;omega)).trans (st.2 j hj)⟩
  have rd {u:NatState} (f:Handles s u) (j:ℕ) (hj:j<12):Value R u (value j) (w.mem j):=get (keep f) lo gt _ hj (fit _ hj)
  have assign {u:NatState} {e:Expr} {v:ℕ} (r:ℕ) (x:Value R u e v):BEval R (.set r e) u 1 (u.put r v):=by rw [←x.1];exact .set x.2
  have id_:Handles s s:=fun _ _=>rfl
  let a:=w.mem 0+6*w.mem 4
  let b:=w.mem 2+6*w.mem 6
  let u:=s.put 26 a
  let v:=u.put 30 b
  let z:=v.put 24 (w.mem 5)
  let t:=z.put 25 (w.mem 7)
  have fu:Handles s u:=id_.set _ _ (by decide)
  have fv:Handles s v:=fu.set _ _ (by decide)
  have fz:Handles s z:=fv.set _ _ (by decide)
  have ft:Handles s t:=fz.set _ _ (by decide)
  have e1:=assign 26 (vbin .add (rd id_ 0 (by decide)) (vbin .mul (vlit s 6 (by omega)) (rd id_ 4 (by decide))))
  have e2:=assign 30 (vbin .add (rd fu 2 (by decide)) (vbin .mul (vlit u 6 (by omega)) (rd fu 6 (by decide))))
  have e3:=assign 24 (rd fv 5 (by decide))
  have e4:=assign 25 (rd fz 7 (by decide))
  refine ⟨t,.seq e1 (.seq e2 (.seq e3 (.seq e4 (.skip _)))),keep ft,?_,?_,?_,?_,ft,rfl,rfl⟩ <;>simp [t,z,v,u,a,b,NatState.put]
private theorem highScratch {j:ℕ} (lo:128 ≤ j):j∉NativeCatalogProbes.scratch:=by
  simp [NativeCatalogProbes.scratch,NativeCatalogSlice.scratch,NativePersistentLCE.scratch,NativeLiteralSliceEqual.scratch,NativeLiteralSliceEqual.rowCells,NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch];omega
private theorem firstBound (a b:List ℕ):lcp a b ≤ a.length:=by
  induction a generalizing b with
  | nil=>simp [lcp]
  | cons x xs ih=>cases b with
    | nil=>simp [lcp]
    | cons y ys=>by_cases eq:x=y <;>simp [lcp,eq] <;>have:=ih ys <;>omega
theorem solution (back strict:Bool) (x y:Slice) (g h q σ:ℕ) (rs:List Round)
    (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (s:NatState) (w:Work)
    (st:Stored g s w) (fit:bounded (cap σ) w)
    (ql:128 ≤ q) (workspace:q+19 ≤ g) (gf:g+11<cap σ) (header:q+19 ≤ h) (hf:h+5<cap σ) (apart:g+12 ≤ h ∨ h+6 ≤ g)
    (pa:128 ≤ w.mem 0) (pb:128 ≤ w.mem 2) (af:w.mem 0+6*w.mem 4+5<q) (bf:w.mem 2+6*w.mem 6+5<q)
    (ph:s.mem 31=h) (dep:s.mem 18=rs.length) (scratchptr:s.mem 37=q) (size:rs.length<cap σ)
    (da:atSlice s.mem (w.mem 0+6*w.mem 4) x) (db:atSlice s.mem (w.mem 2+6*w.mem 6) y)
    (fa:∀i∈words x,i<cap σ) (fb:∀i∈words y,i<cap σ)
    (hx:endpoint back x.doc.word.length x.start x.size) (hy:endpoint back y.doc.word.length y.start y.size)
    (ux:w.mem 5 ≤ x.size) (uy:w.mem 7 ≤ y.size)
    (A:Source (cap σ) q x.doc s.mem) (B:Source (cap σ) q y.doc s.mem)
    (directory:Directory (cap σ) q x.tag y.tag name inv s.mem x.directory y.directory (x.doc.word.map ParseSymbol.letter) (y.doc.word.map ParseSymbol.letter) rs):
    let a:=(NativeCatalogSlice.view back x).drop (w.mem 5)
    let b:=(NativeCatalogSlice.view back y).drop (w.mem 7)
    let d:=lcp a b
    let bit:=if testKey strict a b then 1 else 0
    ∃n t,BEval (cap σ) (checkPair back strict) s n t ∧ n ≤ NativeCatalogProbes.work x y (w.mem 5) (w.mem 7) rs+12 ∧
      Stored g t (w.next (x.size-w.mem 5) (y.size-w.mem 7) d bit) ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀j,saved g h q j → t.mem j=s.mem j := by
  intro a b d bit
  obtain ⟨v,select_,vw,v26,v30,v24,v25,keep,vin,vout⟩:=initSelect st (by omega) (by omega) fit
  have large (j:ℕ) (lo:128 ≤ j):v.mem j=s.mem j:=keep _ (by simp;omega)
  have readX:atSlice v.mem (w.mem 0+6*w.mem 4) x:=fun i hi=>(large _ (by omega)).trans (da i hi)
  have readY:atSlice v.mem (w.mem 2+6*w.mem 6) y:=fun i hi=>(large _ (by omega)).trans (db i hi)
  obtain ⟨n,u,call,cost,ur,ub,uin,uout,f,left,right⟩:=probeLengths back strict x y (w.mem 5) (w.mem 7) _ _ h q σ rs name inv v
    (by omega) (by omega) (by omega) (by omega) (by omega) hf ql header (Or.inl (by omega)) (Or.inl (by omega))
    v26 v30 ((keep 31 (by decide)).trans ph) v24 v25 ((keep 18 (by decide)).trans dep) ((keep 37 (by decide)).trans scratchptr) size
    readX readY fa fb hx hy ux uy (transfer A (fun j lo _=>large j lo)) (transfer B (fun j lo _=>large j lo))
    (transDirectory _ _ _ _ _ directory (fun j lo _=>large j lo))
  have uw:Stored g u w:=⟨(f 6 (by decide) (Or.inl (by omega)) (Or.inl (by omega))).trans vw.1,
    fun j hj=>(f _ (highScratch (by omega)) (by omega) (Or.inr (by omega))).trans (vw.2 j hj)⟩
  have u31:u.mem 31=h:=(f _ (by decide) (Or.inl (by omega)) (Or.inl (by omega))).trans ((keep 31 (by decide)).trans ph)
  have xl:=fa x.size (by simp [NativeCatalogSlice.words])
  have yl:=fb y.size (by simp [NativeCatalogSlice.words])
  have dl:=firstBound a b
  have al:a.length ≤ x.size:=by simp [a,NativeCatalogSlice.view]
  have fitBit:bit<cap σ:=by dsimp only [bit];split <;>omega
  obtain ⟨m,t,consume_,mc,ts,fr⟩:=decision uw fit (by omega) (by omega) (by omega) (by omega) apart u31 left right ur ub
    (by omega) (by omega) (by change lcp a b<cap σ;omega) fitBit
  exact ⟨_,t,.seq select_ (.seq call consume_),by omega,ts,fr.1.trans (uin.trans vin),fr.2.1.trans (uout.trans vout),
    fun j hj=>(fr.2.2 _ hj.2.2.1).trans ((f _ hj.1 hj.2.2.2.1 hj.2.2.2.2).trans (keep j hj.2.1))⟩

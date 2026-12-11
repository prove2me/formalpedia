-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_errata_lexical_view
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:37:13.309976+00:00
-- url     : https://prove2.me/submissions/08d4f290-26e5-4091-9480-d29091c33615

import Definitions.hex_54.hex_02.Def_DynApproxIdx_Main_NativeErrataLexicalView
import Theorems.hex_02.hex_b4.Thm_DynApproxIdx_Main_native_copy_catalog_references
import Theorems.hex_bd.hex_36.Thm_DynApproxIdx_Main_native_stable_sort_catalog_references

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataLexicalView DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeRopePrefix (value slot put)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeMergeCatalog (outside)
set_option maxHeartbeats 1500000

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r < R) (hit : s.mem (g+r)=v) (fit : v < R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r < R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2


private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]

private theorem loadVal {R s e p x} (address : val R s e p) (lo : 128 ≤ p) (word : s.mem p=x) (fit : x < R) :
    val R s (Expr.load e) x := by
  refine ⟨(congrArg s.mem address.1).trans word,address.2,?_,?_⟩
  · rw [address.1]
    exact Or.inr lo
  · rw [address.1,word]
    exact fit

private theorem literal {R k : ℕ} (s : NatState) (p : k < R) : val R s (Expr.lit k) k := ⟨rfl,p⟩


private theorem storeValue {R addr arg s index value} (a : val R s addr index) (b : val R s arg value)
    (low : 128 ≤ index) : BEval R (.store addr arg) s 1 (s.put index value) := by
  rw [←a.1,←b.1]
  exact .store a.2 (Or.inr (a.1 ▸ low)) b.2



private theorem slotVal {R g k : ℕ} (s : NatState) (gReg : s.mem 6=g) (gLo : 128 ≤ g) (bound : g+k < R) :
    val R s (slot k) (g+k) := by
  apply addVal (regVal s 6 g (by decide) gReg (by omega)) (literal s (by omega : k < R))

private theorem finish {R g bank : ℕ} (u : NatState) (low : 128 ≤ g) (room : g+32 < R) (base : u.mem 6=g)
    (ptr : u.mem (g+13)=bank) (fit : bank < R) :
    ∃ d,BEval R publish u 1 d ∧ d.mem (g+24)=bank ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠g+24 → d.mem j=u.mem j := by
  let d:=u.put (g+24) bank
  have found := stored u 13 bank base low (by omega) ptr fit
  have body : BEval R publish u 1 d := storeValue (slotVal u base low (by omega : g+24 < R)) found (by omega)
  exact ⟨d,body,by simp [d,NatState.put],rfl,rfl,fun _ ne=>by simp [d,NatState.put,Function.update_of_ne ne]⟩

theorem solution : NativeErrataLexicalView.Spec := by
  constructor
  · intro m original src dst refs s ready
    let n:=refs.length
    let g:=m.g
    obtain ⟨glo,hi,srcLo,dstLo,srcHi,dstHi,_,_,_⟩:=ready.addresses
    obtain ⟨s8,s9,s60,sOrig⟩:=ready.source
    obtain ⟨u,copy,words,_,_,ui,uo,heapU⟩:=native_copy_catalog_references.1 m.R original src refs s ready.low srcLo
      ready.endFit srcHi (ready.disjoint.elim Or.inr Or.inl) s8 s9 s60 ready.originalAt ready.values
    obtain ⟨a,bank,v,out,ab,sort,chosen,bankV,gV,_,perm,inOrder,stable,rows,vi,vo,heapV⟩:=
      native_stable_sort_catalog_references.1 m src dst refs u ready.stable ready.oracle ready.addresses ready.twice
        (ready.ready u heapU) words ready.values
    have fits : bank < m.R := chosen.elim (fun h=>h.symm ▸ (by omega : src < m.R)) (fun h=>h.symm ▸ (by omega : dst < m.R))
    obtain ⟨d,commit,header,di,doo,heapD⟩:=finish v glo ready.headerRoom gV bankV fits
    have preserve (j : ℕ) (low : 128 ≤ j) (skip : j≠g+24) (old : Protected m src dst n j) : d.mem j=s.mem j :=
      (heapD _ skip).trans ((heapV j old.1 low old.2.1 old.2.2.1 old.2.2.2).trans (heapU j (by omega) old.2.2.1))
    have base := (preserve _ (by omega) (by omega) ready.keepBase).trans sOrig
    have size := (preserve _ (by omega) (by omega) ready.keepSize).trans ready.countAt
    have bankLo : 128 ≤ bank := chosen.elim (fun h=>h.symm ▸ srcLo) (fun h=>h.symm ▸ dstLo)
    have ordered : wordsAt d.mem bank out := by
      intro j jb
      have lengthEq : out.length=n := perm.length_eq
      have outside : g+24 < bank ∨ bank+n ≤ g+24 := by rcases chosen with rfl | rfl;exact ready.headerAway.1;exact ready.headerAway.2
      have away : bank+j≠g+24 := by omega
      exact (heapD _ away).trans (rows j jb)
    have untouched : wordsAt d.mem original refs := by
      intro j jb
      have low := ready.low
      obtain ⟨shape,ne,_⟩:=ready.keepOriginal (original+j) (by omega) (by omega)
      exact (preserve _ (by omega) ne shape).trans (ready.originalAt j jb)
    exact ⟨(3*n+2)+(a+1),bank,d,out,by omega,.seq copy (.seq sort commit),
      (heapD 6 (by omega)).trans gV,header,size,base,chosen,perm,inOrder,stable,ordered,untouched,
      di.trans (vi.trans ui),doo.trans (vo.trans uo),fun j low no _ good=>preserve j low no good⟩
  · intro cmp room
    have putRoom : publish.room := by dsimp [publish,NativeRopePrefix.put,value,slot,Cmd.room,Expr.need];decide
    exact ⟨native_copy_catalog_references.2,native_stable_sort_catalog_references.2 cmp room,putRoom⟩

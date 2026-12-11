-- Prove2me | solution 1 for DynApproxIdx.Main.native_stable_sort_numeric_tags_with_selected_bank
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:35:01.974565+00:00
-- url     : https://prove2.me/submissions/eeec13b6-b4e7-46c5-9fb6-d313a4b228ff

import Definitions.hex_eb.hex_2d.Def_DynApproxIdx_Main_NativeStableNumericBank
import Definitions.hex_64.hex_61.Def_DynApproxIdx_Main_NativeSortNumericTags
import Theorems.hex_62.hex_ab.Thm_DynApproxIdx_Main_native_compare_materialized_errata_tags
import Theorems.hex_bd.hex_36.Thm_DynApproxIdx_Main_native_stable_sort_catalog_references
import Theorems.hex_eb.hex_92.Thm_DynApproxIdx_Main_native_project_sorted_errata_tags

open DynApproxIdx.Main DynApproxIdx.Main.NativeSortNumericTags DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value slot)
open DynApproxIdx.Main.NativeMergeCatalog (Model)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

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


private theorem singletonOrder (a b : ℕ) : [a] ≤ [b] ↔ a ≤ b := by
  rw [le_iff_lt_or_eq, List.cons_lt_cons_iff,List.cons.injEq, le_iff_lt_or_eq]
  simp


private theorem prep {R g a base out n : ℕ} (s : NatState) (glo : 128 ≤ g) (room : g+34<R)
    (gS : s.mem 6=g) (aS : s.mem (g+30)=a) (bS : s.mem (g+13)=base) (oS : s.mem (g+31)=out) (nS : s.mem (g+32)=n)
    (af : a<R) (bf : base<R) (of_ : out<R) (nf : n<R) :
    ∃ d,BEval R NativeSortNumericTags.prepare s 4 d ∧ d.mem 16=a ∧ d.mem 17=base ∧ d.mem 18=out ∧ d.mem 1=n ∧ d.mem 6=g ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,128 ≤ j → d.mem j=s.mem j := by
  let u:=s.put 16 a
  let w:=u.put 17 base
  let v:=w.put 18 out
  let d:=v.put 1 n
  have gU : u.mem 6=g := gS
  have gW : w.mem 6=g := gU
  have gV : v.mem 6=g := gW
  have hU (j : ℕ) (f : 128 ≤ j) : u.mem j=s.mem j := Function.update_of_ne (by omega) _ _
  have hW (j : ℕ) (f : 128 ≤ j) : w.mem j=s.mem j :=
    (Function.update_of_ne (by omega : j≠17) _ _).trans (hU j f)
  have hV (j : ℕ) (f : 128 ≤ j) : v.mem j=s.mem j :=
    (Function.update_of_ne (by omega : j≠18) _ _).trans (hW j f)
  have first : BEval R (.set 16 (value 30)) s 1 u := putValue (stored s 30 a gS glo (by omega) aS af)
  have second : BEval R (.set 17 (value 13)) u 1 w := putValue (stored u 13 base gU glo (by omega) ((hU _ (by omega)).trans bS) bf)
  have third : BEval R (.set 18 (value 31)) w 1 v := putValue (stored w 31 out gW glo (by omega) ((hW _ (by omega)).trans oS) of_)
  have fourth : BEval R (.set 1 (value 32)) v 1 d := putValue (stored v 32 n gV glo (by omega) ((hV _ (by omega)).trans nS) nf)
  exact ⟨d,.seq first (.seq second (.seq third (.seq fourth (.skip _)))),
    by simp [d,v,w,u,NatState.put],by simp [d,v,w,NatState.put],by simp [d,v,NatState.put],by simp [d,NatState.put],
    gV,rfl,rfl,fun j f=>(Function.update_of_ne (by omega : j≠1) _ _).trans (hV j f)⟩

theorem solution : NativeStableNumericBank.Spec := by
  constructor
  · intro m src dst a out tags ids s data headerApart
    obtain ⟨oracle,compRoom⟩:=native_compare_materialized_errata_tags m a tags.length (fun j=>tags[j]!) data.numeric
    have sort:=native_stable_sort_catalog_references
    have roomA:=data.numeric.region
    have idsCap : ∀j∈ids,j < m.R := fun j h=>(data.idsFit j h).trans (by omega)
    obtain ⟨i,base,w,per,tb,execution,chosen,bank,gW,related,perm,ordered,mergeOrder,refs,ip,ot,preserve⟩:=
      sort.1 m src dst ids s data.stable oracle data.fit data.width data.state data.inputIds idsCap
    have dlo:=data.outLow
    have low:=data.numeric.scratch.1
    have room:=data.header
    have bLo : 128 ≤ base := by
      have ⟨_,_,a,b,_⟩:=data.fit
      rcases chosen with rfl | rfl <;> assumption
    have bHi : base+per.length < m.R := by
      have eq:=perm.length_eq
      have ⟨_,_,_,_,a,b,_⟩:=data.fit
      rcases chosen with rfl | rfl <;> omega
    have bSep : out+per.length ≤ base ∨ base+per.length ≤ out := by
      rw [perm.length_eq]
      rcases chosen with rfl|rfl
      · exact data.srcSep
      · exact data.dstSep
    have read (k : ℕ) (hl : k∈([m.g+31,m.g+32]:List ℕ)) : w.mem k=s.mem k := by
      obtain ⟨hold,left,right⟩:=data.preserved k hl
      have hi : m.g+31≤k := by simp at hl;rcases hl with rfl|rfl <;>omega
      exact preserve k hold (by omega) (by unfold NativeCatalogSortPass.control;omega) left right
    obtain ⟨aW,_,actual⟩:=data.numeric.layout w related
    have destW : w.mem (m.g+31)=out := (read _ (by simp)).trans data.outWord
    have lenW : w.mem (m.g+32)=ids.length := (read _ (by simp)).trans data.lenWord
    obtain ⟨v,start,ar,br,dest,nr,gV,vi,vo,keep⟩:=prep w low room gW aW bank destW lenW
      (by omega) (by omega) (by have := data.outFit;omega) (by have := data.outFit;omega)
    have wd : wordsAt v.mem a tags := by
      intro j bound
      exact (keep (a+j) (by have := data.numeric.low;omega)).trans (actual j bound).1
    have rs : wordsAt v.mem base per := fun j b=>(keep _ (by omega)).trans (refs j b)
    have idsBound (j : ℕ) (mem : j∈per) : j < tags.length := data.idsFit j (perm.mem_iff.mp mem)
    have tagsBound (j : ℕ) (mem : j∈tags) : j < m.R := by
      obtain ⟨r,fit,eq⟩:=List.getElem_of_mem mem
      simpa [eq,getElem!_pos tags r fit] using (actual r fit).2
    have outHi : out+per.length < m.R := by rw [perm.length_eq];exact data.outFit
    have tagSep : out+per.length ≤ a ∨ a+tags.length ≤ out := by rw [perm.length_eq];exact data.tagSep
    have input : NativeTagProjection.Input m.R a base out tags per v :=
      ⟨data.numeric.low,bLo,dlo,roomA,bHi,outHi,tagSep,bSep,idsBound,tagsBound,wd,rs,ar,br,dest,nr.trans perm.length_eq.symm⟩
    obtain ⟨j,d,jb,materialized,tagRow,_,di,doo,final,finalFrame⟩:=native_project_sorted_errata_tags.1 m.R a base out tags per v input
    have gD : d.mem 6=m.g := (finalFrame 6 (by decide) (Or.inl (by omega))).trans gV
    have bankD : d.mem (m.g+13)=base := by
      have off : m.g+13 < out ∨ out+per.length ≤ m.g+13 := by
        rw [perm.length_eq]
        exact headerApart
      exact (finalFrame _ (by omega) off).trans ((keep _ (by omega)).trans bank)
    refine ⟨i+(4+j),base,d,per,?_,.seq (data.numeric.code ▸ execution) (.seq start materialized),
      chosen,perm,mergeOrder,final.idWords,?_,tagRow,di.trans (vi.trans ip),doo.trans (vo.trans ot),gD,bankD,final.destReg,
      final.countReg.trans perm.length_eq,?_⟩
    · rw [perm.length_eq] at jb
      omega
    · rw [NativeTagProjection.values,List.pairwise_map]
      exact ordered.imp_of_mem (by
        intro j k aJ aK keyOrder
        rw [data.numeric.key,data.numeric.key,Nat.mod_eq_of_lt (idsBound j aJ),
          Nat.mod_eq_of_lt (idsBound k aK),singletonOrder] at keyOrder
        exact keyOrder)
    · intro p pH pLow pCtl pA pB pOut
      have neq : p≠62 := by omega
      have outside_ : p < out ∨ out+per.length ≤ p := by
        rw [perm.length_eq]
        exact pOut
      exact (finalFrame p neq outside_).trans ((keep p pLow).trans (preserve p pH pLow pCtl pA pB))
  · have cmp : NativeNumericTagOrder.program.room := by
      dsimp [NativeNumericTagOrder.program,NativeNumericTagOrder.readTag,value,slot,Cmd.room,Expr.need]
      decide
    have first : NativeSortNumericTags.prepare.room := by
      dsimp [NativeSortNumericTags.prepare,cmds,value,slot,Cmd.room,Expr.need]
      decide
    exact ⟨native_stable_sort_catalog_references.2 _ cmp,first,native_project_sorted_errata_tags.2⟩

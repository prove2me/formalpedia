-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_errata_catalog_at_offset
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:38:47.256387+00:00
-- url     : https://prove2.me/submissions/fae73c4c-3e0c-4ac5-ac54-f0733daf8e7b

import Definitions.hex_eb.hex_d4.Def_DynApproxIdx_Main_NativePublishErrataCatalogOffset
import Theorems.hex_81.hex_32.Thm_DynApproxIdx_Main_native_publish_sorted_terminal_catalog
import Theorems.hex_e9.hex_35.Thm_DynApproxIdx_Main_native_append_errata_catalog_postings

open DynApproxIdx.Main DynApproxIdx.Main.NativePublishErrataCatalogOffset DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.AnchorTerminalPostings DynApproxIdx.Main.AnchorCartesianRows DynApproxIdx.Main.RangeTableArenas
open DynApproxIdx.Main.IndexedErrata (positions)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeBuildTerminalCatalog (abstractEntries)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000

private theorem positionsAppend (i off : ℕ) (xs ys : List ErrataBuckets.Entry) :
    positions i off (xs++ys)=positions i off xs++positions i (off+xs.length) ys := by
  induction xs generalizing off with
  | nil => simp [positions]
  | cons x xs ih =>
    simp only [List.cons_append,positions,List.length_cons]
    rw [show off+(xs.length+1)=off+1+xs.length by omega,ih]
    split <;> rfl

private theorem positionsCount (i off : ℕ) (xs : List ErrataBuckets.Entry) : (positions i off xs).length ≤ xs.length := by
  induction xs generalizing off with
  | nil => rfl
  | cons x xs ih =>
    simp only [positions,List.length_cons]
    split
    · exact Nat.succ_le_succ (ih (off+1))
    · exact (ih (off+1)).trans (Nat.le_succ _)

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

private theorem addressVal {R frame : ℕ} (u : NatState) (base : u.mem 63=frame) (fit : frame+24 < R) :
    val R u cursorAddress (frame+24) := by
  exact ⟨by change u.mem 63+24=_;rw [base],(regVal u 63 _ (by decide) base (by omega)).2,by change 24 < R;omega⟩

private theorem prepare {R frame side offset n : ℕ} (s : NatState)
    (bounds : 128 ≤ frame ∧ frame+24 < R) (where_ : s.mem 63=frame) (cursor : s.mem (frame+24)=offset)
    (mode : s.mem 36=side) (length : s.mem 39=n) (fit : offset+n < R) (sidefit : side < R) :
    ∃ d,BEval R setup s 4 d ∧ d.mem 40=side ∧ d.mem 45=offset ∧ d.mem 42=offset ∧ d.mem 39=offset+n ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠40 → j≠45 → j≠42 → j≠39 → d.mem j=s.mem j := by
  let a:=s.put 40 side
  let b:=a.put 45 offset
  let c:=b.put 42 offset
  let d:=c.put 39 (offset+n)
  have first : BEval R (.set 40 (reg 36)) s 1 a := putValue (regVal s 36 _ (by decide) mode sidefit)
  have hit : a.mem (frame+24)=offset := by
    have no : frame+24≠40 := by have := bounds.1;omega
    simpa [a,NatState.put,Function.update_of_ne no] using cursor
  have addr:=addressVal a (by simpa [a,NatState.put] using where_) bounds.2
  have load : val R a (.load cursorAddress) offset := by
    refine ⟨by change a.mem (cursorAddress.eval a.mem)=offset;rw [addr.1,hit],addr.2,?_,?_⟩
    · rw [addr.1]
      exact Or.inr (by have := bounds.1;omega)
    · rw [addr.1,hit]
      omega
  have second : BEval R (.set 45 (.load cursorAddress)) a 1 b := putValue load
  have third : BEval R (.set 42 (reg 45)) b 1 c := putValue (regVal b 45 _ (by decide) (by simp [b,NatState.put]) (by omega))
  have idx : c.mem 45=offset := by simp [c,b,NatState.put]
  have count : c.mem 39=n := by simpa [c,b,a,NatState.put] using length
  have total : val R c (reg 45+reg 39) (offset+n) := ⟨by change c.mem 45+c.mem 39=_;rw [idx,count],
    (regVal c 45 _ (by decide) idx (by omega)).2,(regVal c 39 _ (by decide) count (by omega)).2⟩
  have fourth : BEval R (.set 39 (reg 45+reg 39)) c 1 d := putValue total
  refine ⟨d,.seq first (.seq second (.seq third (.seq fourth (.skip _)))),by simp [d,c,b,a,NatState.put],
    by simp [d,c,b,NatState.put],by simp [d,c,NatState.put],by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j u v w z
  simp [d,c,b,a,NatState.put,Function.update_of_ne u,Function.update_of_ne v,Function.update_of_ne w,Function.update_of_ne z]

private theorem commit {R frame offset : ℕ} (s : NatState) (bounds : 128 ≤ frame ∧ frame+24 < R)
    (pr : s.mem 63=frame) (atOffset : s.mem 42=offset) (fit : offset < R) :
    ∃ d,BEval R advance s 1 d ∧ d.mem (frame+24)=offset ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠frame+24 → d.mem j=s.mem j := by
  let d:=s.put (frame+24) offset
  have addr:=addressVal s pr bounds.2
  have out := regVal s 42 _ (by decide) atOffset fit
  have run : BEval R advance s 1 d := by
    have no : 128 ≤ cursorAddress.eval s.mem := by rw [addr.1];have := bounds.1;omega
    have a : BEval R advance s 1 (s.put (cursorAddress.eval s.mem) ((reg 42).eval s.mem)) := .store addr.2 (Or.inr no) out.2
    simpa only [addr.1,out.1] using a
  exact ⟨d,run,by simp [d,NatState.put],rfl,rfl,fun _ ne=>by simp [d,NatState.put,Function.update_of_ne ne]⟩

theorem solution : NativePublishErrataCatalogOffset.Spec := by
  constructor
  · intro back R frame base bank origin side domain input dest prior xs s ready
    let es:=abstractEntries back xs
    have len : es.length=xs.length := by simp [es,abstractEntries]
    have ownersEq : es.map Prod.fst=xs.map NativePublishTerminalCatalog.Entry.owner := by
      simp [es,abstractEntries,List.map_map,Function.comp_def]
    obtain ⟨a,publish,rows,owners,a59,a38,a39,ai,ao,protect⟩:=native_publish_sorted_terminal_catalog.1
      back R base bank input dest xs s ready.project
    have destLo := ready.project.keys.1
    have low (j : ℕ) (h : j < 64) (h38 : j≠38) (h41 : j≠41) (h42 : j≠42) (h43 : j≠43) : a.mem j=s.mem j := by
      refine protect j h38 h41 h42 h43 ⟨.inl (by omega),?_⟩
      intro i hi
      unfold axis cell
      omega
    obtain ⟨frameLo,frameHi⟩:=ready.frameFit
    have a63 := (low 63 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.frameReg
    have a36 := (low 36 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.regSide
    have a49 := (low 49 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.regOrigin
    have offsetA : a.mem (frame+24)=prior.length :=
      (protect _ (by omega) (by omega) (by omega) (by omega) ready.cursorSafe.1).trans ready.offset
    obtain ⟨u,prep,u40,u45,u42,u39,ui,uo,heapU⟩:=prepare a ready.frameFit a63 offsetA a36 a39 ready.total ready.sideFit
    have uBase : u.mem 63=frame := (heapU 63 (by decide) (by decide) (by decide) (by decide)).trans a63
    have u59 := (heapU 59 (by decide) (by decide) (by decide) (by decide)).trans a59
    have u49 := (heapU 49 (by decide) (by decide) (by decide) (by decide)).trans a49
    have u38 := (heapU 38 (by decide) (by decide) (by decide) (by decide)).trans a38
    have counts (id : ℕ) (h : id < domain) : u.mem (countCell base (handle origin id side))=(positions id 0 prior).length := by
      have lou : 128 ≤ countCell base (handle origin id side) := by unfold countCell cell;omega
      exact (heapU _ (by omega) (by omega) (by omega) (by omega)).trans
        ((protect _ (by omega) (by omega) (by omega) (by omega) (ready.counts id h)).trans (ready.priorAt id h).1)
    have data : prefixLists base origin side domain u (fun i=>positions i 0 prior) := by
      intro id hi
      refine ⟨counts _ hi,?_⟩
      intro j jb
      have lou : 128 ≤ axis base (handle origin id side) j := by unfold axis cell;omega
      exact (heapU _ (by omega) (by omega) (by omega) (by omega)).trans
        ((protect _ (by omega) (by omega) (by omega) (by omega) (ready.postings id hi j jb)).trans ((ready.priorAt id hi).2 j jb))
    have bankData : catalog u base bank (es.map Prod.fst) := by
      rw [ownersEq]
      intro i hi
      have lo : 128 ≤ axis base bank i := by unfold axis cell;omega
      exact (heapU _ (by omega) (by omega) (by omega) (by omega)).trans (owners i hi)
    have inside : ∀e∈es,e.1 < domain := by
      intro e he
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp he
      exact ready.within x hx
    have fits : prior.length+es.length < R := by rw [len];exact ready.total
    obtain ⟨v,run,posts,done,_,vi,vo,heapV⟩:=native_append_errata_catalog_postings.1 R base origin side domain bank
      prior.length es (fun i=>positions i 0 prior) u data bankData inside (fun i _=>positionsCount i 0 prior)
      u59 u49 u40 u38 (by simpa only [len] using u39) u42 u45 fits ready.project.arena ready.originFit ready.sideFit
      ready.domainFit ready.project.bankFit (by omega) (fun i h=>(ready.handles i h).1) (fun i h=>(ready.handles i h).2)
    have outsideLow (j : ℕ) (lo : j < 128) : AnchorTerminalPostings.outside base origin side domain j := by
      intro i _
      exact ⟨by unfold countCell cell;omega,fun k=>by unfold axis cell;omega⟩
    have vBase : v.mem 63=frame := (heapV _ (by decide) (by decide) (by decide) (by decide) (outsideLow 63 (by decide))).trans uBase
    obtain ⟨d,final,cursor,di,doo,heapD⟩:=commit v ready.frameFit vBase done fits
    have cost : (7*xs.length+3)+(4+((7*es.length+1)+1))=14*xs.length+9 := by rw [len];omega
    have exec : BEval R program s ((7*xs.length+3)+(4+((7*es.length+1)+1))) d := .seq publish (.seq prep (.seq run final))
    refine ⟨d,cost ▸ exec,?_,?_,by simpa only [len] using cursor,(heapD 63 (by omega)).trans vBase,
      di.trans (vi.trans (ui.trans ai)),doo.trans (vo.trans (uo.trans ao)),?_⟩
    · intro i x hx
      have q : i < xs.length := by
        have index := (List.getElem?_eq_some_iff.mp hx).choose
        simpa using index
      obtain ⟨r0,r1⟩:=rows i x hx
      have restore (k : ℕ) (lower : dest ≤ k) (upper : k < dest+2*xs.length) : d.mem k=a.mem k := by
        obtain ⟨off,ne⟩:=ready.rows k lower upper
        exact (heapD _ ne).trans ((heapV _ (by omega) (by omega) (by omega) (by omega) off).trans
          (heapU _ (by omega) (by omega) (by omega) (by omega)))
      exact ⟨(restore _ (by omega) (by omega)).trans r0,(restore _ (by omega) (by omega)).trans r1⟩
    · intro i hi
      obtain ⟨postCount,postRows⟩:=posts i hi
      have off := ready.cursorSafe.2 i hi
      simp only [positionsAppend,Nat.zero_add]
      exact ⟨(heapD _ off.1.symm).trans postCount,fun j jb=>(heapD _ (off.2 j).symm).trans (postRows j jb)⟩
    · intro j lowj ne away outside
      exact (heapD _ ne).trans ((heapV _ (by omega) (by omega) (by omega) (by omega) outside).trans
        ((heapU _ (by omega) (by omega) (by omega) (by omega)).trans
          (protect _ (by omega) (by omega) (by omega) (by omega) away)))
  · have readRoom : setup.room := by dsimp [setup,cmds,Cmd.room,Expr.need,cursorAddress,NativeErrataCallFrame.address];decide
    have endRoom : advance.room := by dsimp [advance,Cmd.room,Expr.need,cursorAddress,NativeErrataCallFrame.address];decide
    exact ⟨native_publish_sorted_terminal_catalog.2,readRoom,native_append_errata_catalog_postings.2,endRoom⟩

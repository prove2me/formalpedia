-- Prove2me | solution 1 for DynApproxIdx.Main.native_read_fallback_query_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:52:39.234231+00:00
-- url     : https://prove2.me/submissions/86792761-a9bc-4de3-a815-ff09bccad25c

import Definitions.hex_0d.hex_2b.Def_DynApproxIdx_Main_NativeFallbackQueryInput
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_5f.hex_e8.Thm_DynApproxIdx_Main_native_read_raw_query_pattern

open DynApproxIdx.Main DynApproxIdx.Main.NativeFallbackQueryInput DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000

private theorem restoreControls {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (space : 128 ≤ frame) (fit : frame+k+rs.length < R) (base : s.mem 63=frame)
    (eq : xs.length=rs.length) (nd : rs.Nodup) (range : ∀ r∈rs,r < 63) (values : ∀ x∈xs,x < R)
    (stored : wordsAt s.mem (frame+k) xs) :
    ∃ d,BEval R (NativeErrataCallFrame.restore k rs) s rs.length d ∧
      rs.map d.mem=xs ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀ j,j∉rs → d.mem j=s.mem j) := by
  obtain ⟨d,run,valuesD,baseD,ip,ot,preserve⟩:=native_save_and_restore_errata_call_frame.2.1 R frame k rs xs s
    space fit base eq nd range values stored
  refine ⟨d,run,?_,baseD,ip,ot,?_⟩
  · apply List.ext_getElem?
    intro i
    by_cases inRange : i < rs.length
    · have h : i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem h]
      exact congrArg some (valuesD i rs[i] xs[i] (List.getElem?_eq_getElem inRange) (List.getElem?_eq_getElem h))
    · have h : ¬ i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      rfl
  · exact preserve

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

open DynApproxIdx.Main.NativeRawSearch (Args)

private theorem regSmall (r : ℕ) (isReg : r∈registers) : r<63 := by simp [registers] at isReg;omega

private theorem formArgs {R k m n : ℕ} (κ : QKind) (s : NatState) (big : 128<R)
    (sizes : k<R ∧ m<R ∧ n<R) (regs : s.mem 0=m ∧ s.mem 4=2+κ.code ∧ s.mem 5=n ∧ s.mem 6=k) :
    ∃ d,BEval R decode s 5 d ∧ Args d k m n (reportingKind κ) ∧ d.mem 31=(if ShortWindow.canEdit κ then 1 else 0) ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠0 → j≠1 → j≠2 → j≠4 → j≠31 → d.mem j=s.mem j := by
  obtain ⟨len,tag,text,budget⟩:=regs
  let a:=s.put 1 m
  let b:=a.put 2 n
  let c:=b.put 0 k
  let u:=c.put 31 (if ShortWindow.canEdit κ then 1 else 0)
  let d:=u.put 4 (if reportingKind κ then 1 else 0)
  have first : BEval R (.set 1 (reg 0)) s 1 a := putValue (regVal s 0 _ (by decide) len sizes.2.1)
  have second : BEval R (.set 2 (reg 5)) a 1 b :=
    putValue (regVal a 5 _ (by decide) (by simpa [a,NatState.put] using text) sizes.2.2)
  have third : BEval R (.set 0 (reg 6)) b 1 c :=
    putValue (regVal b 6 _ (by decide) (by simpa [b,a,NatState.put] using budget) sizes.1)
  have c4 : c.mem 4=2+κ.code := by simpa [c,b,a,NatState.put] using tag
  have tagFit : 2+κ.code<R := by cases κ <;> simp [QKind.code] <;> omega
  have enter : BEval R (.set 31 mode) c 1 u := by
    refine putValue ⟨?_,⟨⟨Or.inl (by decide),c4.symm ▸ tagFit⟩,by change 2<R;omega⟩,by change 2<R;omega⟩
    change (c.mem 4-2)/2=_
    rw [c4]
    cases κ <;> rfl
  have u4 : u.mem 4=2+κ.code := by simpa [u,NatState.put] using c4
  have stop : BEval R (.set 4 report) u 1 d := by
    refine putValue ⟨?_,⟨Or.inl (by decide),u4.symm ▸ tagFit⟩,by change 2<R;omega⟩
    change u.mem 4%2=_
    rw [u4]
    cases κ <;> rfl
  refine ⟨d,.seq first (.seq second (.seq third (.seq enter (.seq stop (.skip _))))),?_,
    by simp [d,u,NatState.put],rfl,rfl,?_⟩
  · exact ⟨by simp [d,u,c,NatState.put],by simp [d,u,c,b,a,NatState.put],by simp [d,u,c,b,NatState.put],by simp [d,NatState.put]⟩
  · intro j a0 a1 a2 a4 a31
    simp [d,u,c,b,a,NatState.put,Function.update_of_ne a0,Function.update_of_ne a1,Function.update_of_ne a2,
      Function.update_of_ne a4,Function.update_of_ne a31]

theorem solution : NativeFallbackQueryInput.Spec := by
  constructor
  · intro R frame a b tmp root inv k n κ P tail s ready
    obtain ⟨frameLo,fit⟩:=ready.frameBounds
    obtain ⟨baseLo,baseFit⟩:=ready.buffer
    obtain ⟨len,tag,text,budget⟩:=ready.encoded
    let u:=s.put 63 frame
    have begin : BEval R (.set 63 (.lit frame)) s 1 u := .set (by change frame<R;omega)
    have pointer : u.mem 63=frame := by simp [u,NatState.put]
    have carry (j : ℕ) (no : j≠63) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne no]
    have values (j : ℕ) (mem : j∈[a,b,tmp,root,inv]) : j<R := ready.values j (by simp at mem ⊢;tauto)
    obtain ⟨v,read,controls,v63,vi,vo,heapV⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=0) (rs:=registers) (xs:=[a,b,tmp,root,inv]) frameLo (by simpa [registers] using fit)
      pointer rfl (by decide) regSmall values (by intro j jb;simpa using (carry (frame+j) (by omega)).trans (ready.config j jb))
    have stored : v.mem 16=a ∧ v.mem 17=b ∧ v.mem 37=tmp ∧ v.mem 40=root ∧ v.mem 48=inv := by
      simpa [registers] using controls
    have same (j : ℕ) (fit : j∉registers) (no : j≠63) : v.mem j=s.mem j := (heapV j fit).trans (carry j no)
    obtain ⟨w,ingest,pattern,_,wi,wo,heapW⟩:=native_read_raw_query_pattern.1 R a P tail v baseLo baseFit stored.1
      ((same 0 (by decide) (by decide)).trans len) (vi.trans ready.dataIn) ready.letters
    have unchanged (j : ℕ) (lo : j<61) : w.mem j=v.mem j := heapW j ⟨by omega,by omega,Or.inl (by omega)⟩
    have low (j : ℕ) (lo : j<61) (away : j∉registers) : w.mem j=s.mem j := (unchanged j lo).trans (same j away (by omega))
    have wRegs : w.mem 0=P.length ∧ w.mem 4=2+κ.code ∧ w.mem 5=n ∧ w.mem 6=k :=
      ⟨(low _ (by decide) (by decide)).trans len,(low _ (by decide) (by decide)).trans tag,
        (low _ (by decide) (by decide)).trans text,(low _ (by decide) (by decide)).trans budget⟩
    obtain ⟨d,args,actual,modeD,di,doo,heapD⟩:=formArgs (R:=R) κ w (by omega)
      ⟨ready.values _ (by simp),by omega,ready.values _ (by simp)⟩ wRegs
    have memory (j : ℕ) (big : 128≤j) : d.mem j=w.mem j := heapD j (by omega) (by omega) (by omega) (by omega) (by omega)
    have preserved (j : ℕ) (x : j<61) (a0 : j≠0) (a1 : j≠1) (a2 : j≠2) (a4 : j≠4) (a31 : j≠31) : d.mem j=v.mem j :=
      (heapD _ a0 a1 a2 a4 a31).trans (unchanged _ x)
    have run : BEval R (program frame) s ((1+5)+((4*P.length+2)+5)) d := .seq (.seq begin read) (.seq ingest args)
    refine ⟨d,by simpa only [show (1+5)+((4*P.length+2)+5)=4*P.length+13 by omega] using run,actual,
      (preserved 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stored.1,
      (preserved 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stored.2.1,
      (preserved 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stored.2.2.1,
      (preserved 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stored.2.2.2.1,
      (preserved 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stored.2.2.2.2,
      modeD,fun j ib=>(memory _ (by omega)).trans (pattern j ib),di.trans wi,doo.trans (wo.trans vo),?_⟩
    intro j guard off
    have apart (p : ℕ) (inScratch : p∈scratch) : j≠p := fun h=>guard (h.symm ▸ inScratch)
    exact (heapD _ (apart 0 (by decide)) (apart 1 (by decide)) (apart 2 (by decide)) (apart 4 (by decide)) (apart 31 (by decide))).trans
      ((heapW _ ⟨apart 61 (by decide),apart 62 (by decide),off⟩).trans
        (same _ (fun h=>guard (by simp [registers] at h;simp [scratch];tauto)) (apart 63 (by decide))))
  · intro frame
    refine ⟨⟨?_,(native_save_and_restore_errata_call_frame.2.2 0 registers regSmall).2⟩,native_read_raw_query_pattern.2,?_⟩
    · dsimp [Cmd.room,Expr.need]
      decide
    · dsimp [decode,cmds,mode,report,Cmd.room,Expr.need]
      decide

-- Prove2me | solution 1 for DynApproxIdx.Main.native_copy_raw_pattern_on_late_rejection
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:15:38.753336+00:00
-- url     : https://prove2.me/submissions/cdf259ef-91ab-441f-a85b-7dd0b61f1563

import Definitions.hex_76.hex_cf.Def_DynApproxIdx_Main_NativeCopyLateQueryPattern
import Theorems.hex_2c.hex_99.Thm_DynApproxIdx_Main_native_copy_query_input_for_late_fallback
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeCopyLateQueryPattern DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeRetainIngressPattern (stored)
open DynApproxIdx.Main.FixedScaleQueryArena (frame limit)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]
private theorem onReg {R r v : ℕ} {s : NatState} (lo : r < 64) (fit : v < R) (atR : s.mem r=v) :
    (reg r).small R s.mem := ⟨.inl lo,atR.symm ▸ fit⟩

theorem solution : NativeCopyLateQueryPattern.Spec := by
  constructor
  · intro R U H row pop pat s init rowFloor rowFit popFit r62 word
    let f:=frame U H
    let O:=stored U H
    have VU : U ≤ limit U H := by unfold limit;omega
    have OEq : O+8*U=limit U H := by
      unfold O stored NativeEnterRejectedMode.pattern limit
      omega
    obtain ⟨large,fit,lenFit⟩:=init.region
    obtain ⟨fAt,uAt,nAt⟩:=init.fields
    have fFloor : 128 ≤ f := by dsimp [f,frame];omega
    have fFit : f+32<R := by dsimp [f,frame];omega
    have OLow : 256 ≤ O := by unfold O stored NativeEnterRejectedMode.pattern;omega
    have OFit : O+pat.length<f := by dsimp [f,frame];omega
    have APart : O+pat.length≤NativeBindQueryIngress.raw U H := by unfold NativeBindQueryIngress.raw;omega
    let a:=s.put 38 pop
    have atRow : (reg 62+1 : Expr).eval s.mem=row+1 := by change s.mem 62+1=_;rw [r62]
    have count : BEval R NativeSealQueryParse.count s 1 a := by
      change BEval _ (.set 38 (.load (reg 62+1))) _ _ (s.put 38 pop)
      rw [←word,←atRow]
      exact .set ⟨⟨onReg (by decide) (by omega) r62,by change 1<R;omega⟩,
        by rw [atRow];exact .inr (by omega),by rw [atRow,word];exact popFit⟩
    have a38 : a.mem 38=pop := updateAt _ _ _
    have guard : (Expr.lit 1).small R a.mem ∧ (reg 38).small R a.mem :=
      ⟨by change 1<R;omega,onReg (by decide) popFit a38⟩
    have af : a.mem 63=f := (updateAway s 38 63 pop (by decide)).trans fAt
    have a62 : a.mem 62=row := (updateAway s 38 62 pop (by decide)).trans r62
    by_cases rejected : 1 < pop
    · have value : (Expr.lit 1).eval a.mem < (reg 38).eval a.mem := by change 1< a.mem 38;omega
      obtain ⟨b,put,rowWords,bf,bi,bo,bFrame⟩:=native_save_and_restore_errata_call_frame.1
        R f 31 [62] a fFloor (by simpa using fFit) af (by
          intro r hr
          have eq : r=62 := by simpa using hr
          subst r
          exact ⟨by decide,a62.symm ▸ (by omega)⟩)
      have saveRow : b.mem (f+31)=row := by simpa [a62] using rowWords 0 (by change 0 < 1;decide)
      have heapB (j : ℕ) (reg : j≠38) (src : j≠f+31) : b.mem j=s.mem j :=
        (bFrame j (by simp;omega)).trans (updateAway s 38 j pop reg)
      have bReady : NativeRetainIngressPattern.Input R U H pat b := by
        refine ⟨init.region,⟨bf,(heapB _ (by omega) (by omega)).trans uAt,
          (heapB _ (by change 155≠38;decide) (by change 155≠f+31;omega)).trans nAt⟩,?_,init.fits⟩
        intro j hj
        have b : NativeBindQueryIngress.raw U H ≥ f+32 ∨ NativeBindQueryIngress.raw U H+pat.length ≤ f :=
          .inr (by unfold NativeBindQueryIngress.raw f frame;omega)
        exact (heapB _ (by unfold NativeBindQueryIngress.raw;omega) (by omega)).trans (init.rawWords j hj)
      obtain ⟨c,work,done,_,ci,co,cFrame⟩:=native_copy_query_input_for_late_fallback.1 R U H pat b bReady
      have cf : c.mem 63=f := (cFrame 63 (by decide) (.inl (by omega))).trans bf
      have held : c.mem (f+31)=row := (cFrame _ (by simp [NativeRetainIngressPattern.regs];omega) (.inr (by omega))).trans saveRow
      have heldWords : wordsAt c.mem (f+31) [row] := by
        intro i hi
        have z : i=0 := by simp at hi;omega
        subst i
        simpa using held
      obtain ⟨d,restore,fields,df,di,doo,dFrame⟩:=native_save_and_restore_errata_call_frame.2.1
        R f 31 [62] [row] c fFloor (by simpa using fFit) cf rfl (by decide) (by decide)
        (by intro j h; have eq : j=row := by simpa using h
            rw [eq]
            omega) heldWords
      have full : BEval R copy a (1+(3*pat.length+5+1)) d := .seq put (.seq work restore)
      refine ⟨1+(1+(1+(3*pat.length+5+1))),d,by simp [rejected];omega,
        .seq count (.yes guard value full),?_,fields 0 62 row rfl rfl,df,di.trans (ci.trans bi),doo.trans (co.trans bo),
        fun _ _ h=>False.elim (by omega),?_⟩
      · intro _ j hj
        exact (dFrame _ (by simp;omega)).trans (done j hj)
      · intro j low no outside
        simp only [modified,List.mem_cons,List.mem_nil_iff,or_false,not_or] at low
        by_cases r : j=62
        · subst j
          exact (fields 0 62 row rfl rfl).trans r62.symm
        · exact (dFrame _ (by simp [r])).trans
            ((cFrame _ (by simp [NativeRetainIngressPattern.regs,low.1,low.2.1,low.2.2.2,r]) outside).trans
              (heapB _ low.2.2.1 no))
    · have value : (reg 38).eval a.mem ≤ (Expr.lit 1).eval a.mem := by change a.mem 38 ≤ 1;omega
      exact ⟨2,a,by simp [rejected],.seq count (.no guard value (.skip _)),(fun h=>False.elim (rejected h)),
        a62,af,rfl,rfl,fun j h _=>updateAway _ _ _ _ h,fun j h _ _=>updateAway _ _ _ _
          (by simp [modified] at h;omega)⟩
  · have one : ∀j∈([62] : List ℕ),j< 63 := by simp
    have both := native_save_and_restore_errata_call_frame.2.2 31 [62] one
    exact ⟨by dsimp [NativeSealQueryParse.count,Cmd.room,Expr.need];decide,
      by decide,⟨both.1,native_copy_query_input_for_late_fallback.2,both.2⟩,trivial⟩

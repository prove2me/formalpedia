-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_query_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T17:11:53.730471+00:00
-- url     : https://prove2.me/submissions/5e49b88c-d97a-4c2a-a6e4-2efe60e49dc4

import Definitions.hex_07.hex_1d.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryInput
import Theorems.hex_cf.hex_08.Thm_DynApproxIdx_Main_native_query_pattern_cutoff
import Theorems.hex_5c.hex_2b.Thm_DynApproxIdx_Main_native_drain_pattern_input
import Theorems.hex_85.hex_37.Thm_DynApproxIdx_Main_native_read_fallback_query_input

open DynApproxIdx.Main DynApproxIdx.Main.NativeBoundedFallbackQueryInput
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeRawSearch (Args)

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (hr : r<64) (hv : s.mem r=v) (bound : v<R) :
    val R s (reg r) v := ⟨hv,Or.inl hr,hv ▸ bound⟩
private theorem setVal {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2
private theorem yesVal {R s a b av bv c d n t} (ha : val R s a av) (hb : val R s b bv)
    (lt : av<bv) (run : BEval R c s n t) : BEval R (.ifLt a b c d) s (1+n) t :=
  .yes ⟨ha.2,hb.2⟩ (ha.1 ▸ hb.1 ▸ lt) run
private theorem noVal {R s a b av bv c d n t} (ha : val R s a av) (hb : val R s b bv)
    (ge : bv≤av) (run : BEval R d s n t) : BEval R (.ifLt a b c d) s (1+n) t :=
  .no ⟨ha.2,hb.2⟩ (ha.1 ▸ hb.1 ▸ ge) run

theorem solution : NativeBoundedFallbackQueryInput.Spec := by
  constructor
  · intro R frame a b tmp root inv k n κ P tail s input
    rcases input with ⟨frameBounds,baseBound,bufferBound,config,encoded,values,dataIn,letters,sizeBound⟩
    obtain ⟨len,tag,text,budget⟩ := encoded
    obtain ⟨c,cutRun,cutState,cutIn,cutOut,cutFrame⟩ :=
      native_query_pattern_cutoff.1 R n k κ s
        ⟨⟨by omega,values n (by simp),values k (by simp)⟩,⟨tag,text,budget⟩⟩
    have c0 : c.mem 0=P.length := (cutFrame 0 (by decide)).trans len
    have c4 : c.mem 4=2+κ.code := (cutFrame 4 (by decide)).trans tag
    have c5 : c.mem 5=n := (cutFrame 5 (by decide)).trans text
    have c6 : c.mem 6=k := (cutFrame 6 (by decide)).trans budget
    have cInput : c.input=P++tail := cutIn.trans dataIn
    have cOutput : c.output=s.output := cutOut
    have cutValue : c.mem 7=cutoff κ n k := by simpa [cutoff] using cutState
    have cbase : c.mem 16=s.mem 16 := cutFrame 16 (by decide)
    have condCut := regVal c 7 (cutoff κ n k) (by decide) cutValue sizeBound.2
    have condLen := regVal c 0 P.length (by decide) c0 sizeBound.1
    by_cases long : cutoff κ n k<P.length
    · let g:=c.put 58 1
      have setG : BEval R (.set 58 1) c 1 g := .set (by change 1<R; omega)
      have g0 : g.mem 0=P.length := by simpa [g,NatState.put] using c0
      have gInput : g.input=P++tail := by simpa [g,NatState.put] using cInput
      obtain ⟨d,drain,done,di,doo,frameD⟩ := native_drain_pattern_input.1 R P tail g
        (by omega) sizeBound.1 g0 gInput letters
      have routeRun : BEval R (route frame) c (1+(1+(3*P.length+2))) d :=
        yesVal condCut condLen long (.seq setG drain)
      have flag : d.mem 58=1 := by
        have h58 : 58∉NativeDrainPatternInput.scratch := by simp [NativeDrainPatternInput.scratch]
        calc d.mem 58=g.mem 58 := frameD 58 h58
          _=1 := by simp [g,NatState.put]
      have run : BEval R (program frame) s (2+(1+(1+(3*P.length+2)))) d := .seq cutRun routeRun
      refine ⟨3*P.length+6,d,by omega,by simpa only [program,show 2+(1+(1+(3*P.length+2)))=3*P.length+6 by omega] using run,
        di,?_,Or.inl ⟨long,flag⟩⟩
      simpa [doo,cOutput]
    · have short : P.length≤cutoff κ n k := by omega
      have buf : a+P.length<R := by omega
      let g:=c.put 58 0
      have setG : BEval R (.set 58 0) c 1 g := .set (by change 0<R; omega)
      have gEncoded : g.mem 0=P.length ∧ g.mem 4=2+κ.code ∧ g.mem 5=n ∧ g.mem 6=k := by
        simp [g,NatState.put,c0,c4,c5,c6]
      have gInput : g.input=P++tail := by simpa [g,NatState.put] using cInput
      have cConfig : wordsAt c.mem frame [a,b,tmp,root,inv] := by
        intro i hi
        rw [cutFrame (frame+i) (by omega)]
        exact config i hi
      have gConfig : wordsAt g.mem frame [a,b,tmp,root,inv] := by
        intro i hi
        simpa [g,NatState.put,Function.update_of_ne (by omega : frame+i≠58)] using cConfig i hi
      have gValues : ∀j∈[a,b,tmp,root,inv,k,n],j<R := by
        intro j hj; exact values j hj
      have oldInput : NativeFallbackQueryInput.Input R frame a b tmp root inv k n κ P tail g :=
        ⟨frameBounds,⟨baseBound,buf⟩,gConfig,gEncoded,gValues,gInput,letters⟩
      obtain ⟨d,oldRun,args,d16,d17,d37,d40,d48,d31,words,di,doo,frameOld⟩ :=
        native_read_fallback_query_input.1 R frame a b tmp root inv k n κ P tail g oldInput
      have flag : d.mem 58=0 := by
        have h58 : 58∉NativeFallbackQueryInput.scratch := by decide
        have hbuf : 58<a ∨ a+P.length≤58 := by omega
        calc d.mem 58=g.mem 58 := frameOld 58 h58 hbuf
          _=0 := by simp [g,NatState.put]
      have shortRun : BEval R (shortRoute frame) c (1+(4*P.length+13)) d := by
        change BEval R (.seq (.set 58 0) (NativeFallbackQueryInput.program frame)) c _ d
        exact .seq setG oldRun
      have routeRun : BEval R (route frame) c (1+(1+(4*P.length+13))) d :=
        noVal condCut condLen (by omega) shortRun
      have run : BEval R (program frame) s (2+(1+(1+4*P.length+13))) d := .seq cutRun routeRun
      have preserved : ∀j,j∉scratch → (j<a ∨ a+P.length≤j) → d.mem j=s.mem j := by
        intro j hj outside
        have hjNew : j∉scratch := by
          intro h
          exact hj (by simp [scratch] at h ⊢; tauto)
        have h58 : j≠58 := by intro h; apply hjNew; simp [scratch,h]
        have h7 : j≠7 := by intro h; apply hjNew; simp [scratch,h]
        have hjOld : j∉NativeFallbackQueryInput.scratch := by
          intro h
          apply hjNew
          simp [scratch,h]
        calc d.mem j=g.mem j := frameOld j hjOld outside
          _=c.mem j := by simp [g,NatState.put,Function.update_of_ne h58]
          _=s.mem j := cutFrame j h7
      have runExact : BEval R (program frame) s (4*P.length+17) d := by
        simpa only [program,show 2+(1+(1+4*P.length+13))=4*P.length+17 by omega] using run
      refine ⟨4*P.length+17,d,by rfl,runExact,di,?_,Or.inr ⟨short,flag,args,d16,d17,d37,d40,d48,d31,words,preserved⟩⟩
      simpa [doo,cOutput]
  · intro frame
    change NativeQueryPatternCutoff.program.room ∧ (route frame).room
    constructor
    · dsimp [NativeQueryPatternCutoff.program,Cmd.room,Expr.need]
      decide
    · dsimp [route,longRoute,shortRoute,Cmd.room,Expr.need]
      constructor
      · decide
      · constructor
        · constructor
          · decide
          · exact native_drain_pattern_input.2
        · constructor
          · decide
          · exact native_read_fallback_query_input.2 frame

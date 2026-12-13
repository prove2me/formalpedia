-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_query_pattern_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T16:36:24.860931+00:00
-- url     : https://prove2.me/submissions/9dc97ffe-4738-46af-a7ab-f2e54245b39b

import Definitions.hex_2e.hex_02.Def_DynApproxIdx_Main_NativeBoundedQueryPatternInput
import Theorems.hex_cf.hex_08.Thm_DynApproxIdx_Main_native_query_pattern_cutoff
import Theorems.hex_10.hex_59.Thm_DynApproxIdx_Main_native_bounded_pattern_stream
import Theorems.hex_9c.hex_77.Thm_DynApproxIdx_Main_native_bounded_pattern_buffer

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedQueryPatternInput
open DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeBoundedQueryPatternInput.Spec := by
  constructor
  · intro R base n k κ P tail s input
    rcases input with ⟨⟨regBound,baseBound,nBound,kBound,lenBound,cutBound⟩,
      ⟨length,encoded,oldText,credit,baseAt⟩,dataIn,letters,buffer⟩
    obtain ⟨u,cutRun,cutState,cutIn,cutOut,cutFrame⟩ :=
      (native_query_pattern_cutoff.1 R n k κ s
        ⟨⟨regBound,nBound,kBound⟩,⟨encoded,oldText,credit⟩⟩)
    have uLength : u.mem 0=P.length := by
      simpa using (cutFrame 0 (by decide : 0≠7)).trans length
    have uBase : u.mem 16=base := by
      simpa using (cutFrame 16 (by decide : 16≠7)).trans baseAt
    have uCut : u.mem 7=cutoff κ n k := by simpa [cutoff] using cutState
    have uInput : u.input=P++tail := cutIn.trans dataIn
    have streamInput : NativeBoundedPatternStream.Input R base (cutoff κ n k) P tail u :=
      ⟨⟨regBound,baseBound,cutBound⟩,lenBound,buffer,uLength,uCut,uBase,uInput,letters⟩
    constructor
    · intro long
      obtain ⟨d,streamRun,flag,di,doo,frame⟩ :=
        (native_bounded_pattern_stream.1 R base (cutoff κ n k) P tail u streamInput).1 long
      refine ⟨d,?_,flag,di,?_,?_⟩
      · simpa only [program,show 2+(3*P.length+5)=3*P.length+7 by omega] using
          (show BEval R program s (2+(3*P.length+5)) d from .seq cutRun streamRun)
      · calc
          d.output=u.output := doo
          _=s.output := cutOut
      · intro j hj
        have hparts : j≠7 ∧ j∉NativeBoundedPatternBuffer.scratch := by
          simpa [scratch] using hj
        have h7 := hparts.1
        have hbuf := hparts.2
        calc
          d.mem j = u.mem j := frame j hbuf
          _ = s.mem j := cutFrame j h7
    · intro short
      obtain ⟨d,streamRun,flag,words,di,doo,frame⟩ :=
        (native_bounded_pattern_stream.1 R base (cutoff κ n k) P tail u streamInput).2 short
      refine ⟨d,?_,flag,words,di,?_,?_⟩
      · simpa only [program,show 2+(4*P.length+5)=4*P.length+7 by omega] using
          (show BEval R program s (2+(4*P.length+5)) d from .seq cutRun streamRun)
      · calc
          d.output=u.output := doo
          _=s.output := cutOut
      · intro j hj7 hj58 hj61 hj62 outside
        have copied := frame j hj58 hj61 hj62 outside
        calc
          d.mem j = u.mem j := copied
          _ = s.mem j := cutFrame j hj7
  · constructor
    · dsimp [NativeQueryPatternCutoff.program,Cmd.room,Expr.need]
      decide
    · exact native_bounded_pattern_buffer.2

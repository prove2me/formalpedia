-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_query_physical
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T17:32:37.086309+00:00
-- url     : https://prove2.me/submissions/574efb0b-39fe-41ed-868e-689a2e9d6933

import Definitions.hex_8c.hex_bc.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryPhysical
import Theorems.hex_2d.hex_9b.Thm_DynApproxIdx_Main_native_bounded_fallback_query_ram
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackQueryPhysical
open DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

theorem solution : NativeBoundedFallbackQueryPhysical.Spec := by
  intro σ bits frame B top root inv a b tmp k x names P T tail κ s input wide R η pc c entry code start
  obtain ⟨i,q,out,bound,ram,answer,inputQ,outputQ,branch⟩ :=
    native_bounded_fallback_query_ram.1 (cap σ) frame B top root inv a b tmp k x names P T tail κ s input
  have room : (command frame).room := native_bounded_fallback_query_ram.2 frame
  obtain ⟨ticks,tickBound,pcEnd,matchesOut,early,space⟩ := native_command_link
    (command frame) room σ bits wide s q i ram R η pc c entry code start
  refine ⟨ticks,out,q,?_,answer,?_,?_,?_,matchesOut,fun j hj=>(early j hj).2.2,space⟩
  · exact Nat.le_trans tickBound (Nat.mul_le_mul_left _ bound)
  · exact pcEnd
  · calc
      (run R η c ticks).input=q.input := matchesOut.input
      _=tail := inputQ
  · calc
      (run R η c ticks).output=q.output := matchesOut.output
      _=s.output++out := outputQ
      _=c.output++out := by
        have outStart : s.output=c.output := by simpa [view] using start.output.symm
        rw [outStart]

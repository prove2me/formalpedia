-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_isolated_static_build_quantum
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:54:06.680691+00:00
-- url     : https://prove2.me/submissions/07d3f67f-4bbd-421a-8e48-cbe155aaa166

import Definitions.hex_3a.hex_05.Def_DynApproxIdx_Main_NativeRunIsolatedBuildQuantum
import Theorems.hex_88.hex_24.Thm_DynApproxIdx_Main_native_rebase_isolated_static_build_source
import Theorems.hex_82.hex_e1.Thm_DynApproxIdx_Main_native_replay_known_static_build_for_exact_credit

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeRunIsolatedBuildQuantum
open DynApproxIdx.Main.NativeIsolatedStaticSource (withAmbient live same)
open DynApproxIdx.Main.NativeSharedBuildStep (accessible visible image mapped)

theorem solution : NativeRunIsolatedBuildQuantum.Spec := by
  intro w f steps progress credit pc A Q P ops η ω s c input fit repr pointer wide ctr entry placed
  let src:=withAmbient A s (view c)
  obtain ⟨srcOK,rep⟩:=native_rebase_isolated_static_build_source.2 w f steps progress A Q ops η s (view c) input fit repr
  obtain ⟨cost,bound,left,remaining,exactSrc,frame,early,coins⟩:=
    native_replay_known_static_build_for_exact_credit w f steps progress credit pc Q P ops η ω src c srcOK.source
      fit rep pointer wide ctr entry placed
  let used:=min credit (steps-progress)
  have lasts : progress+used ≤ steps := by
    have le : used ≤ steps-progress := min_le_right _ _
    omega
  have initial : same A s src := ⟨rfl,fun i h=>by simp [src,withAmbient,h]⟩
  obtain ⟨mem,keep,_,_,_⟩:=native_rebase_isolated_static_build_source.1 w f steps A Q ops η η s src input initial (progress+used) lasts
  refine ⟨cost,bound,left,remaining,⟨exactSrc.1.trans mem.1.symm,fun i vis active=>(mem.2 i active).trans (exactSrc.2 i vis)⟩,
    frame,?_,early,coins⟩
  intro i hi off
  have notLow : ¬i<128 := by have := hi.1;omega
  have notOwned : ¬live A i := fun x=>x.elim notLow off
  have after := exactSrc.2 i (.inr hi)
  have outside : src.mem i=c.mem i := by simp [src,withAmbient,notOwned,view]
  have plain : image f (view (run P ω c cost)) i=(run P ω c cost).mem i := by
    simp [image,mapped,notLow,view]
  rw [plain] at after
  exact after.symm.trans ((keep i notOwned).trans outside)

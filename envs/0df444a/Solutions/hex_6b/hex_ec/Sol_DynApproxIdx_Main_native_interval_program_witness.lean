-- Prove2me | solution 1 for DynApproxIdx.Main.native_interval_program_witness
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T00:10:15.855392+00:00
-- url     : https://prove2.me/submissions/247dcd4e-b643-467a-a402-6ce6117ad832

import Definitions.hex_1b.hex_4d.Def_DynApproxIdx_Main_NativeIntervalProgramWitness
import Theorems.hex_e4.hex_f9.Thm_DynApproxIdx_Main_native_clipped_interval_candidate_lookup
import Theorems.hex_60.hex_92.Thm_DynApproxIdx_Main_native_interval_answer_witness

open DynApproxIdx.Main DynApproxIdx.Main.NativeIntervalProgramWitness
open DynApproxIdx.Main.NativeIntervalLookup

theorem solution : NativeIntervalProgramWitness.Spec := by
  intro σ a s valid context lo hi
  obtain ⟨n,d,bound,run,answer,_,_,_,_,_⟩ :=
    native_clipped_interval_candidate_lookup.1 σ a s valid context lo hi
  refine ⟨n,d,bound,run,?_⟩
  intro positive
  by_cases h : a.answer
  · exact native_interval_answer_witness a h
  · simp [h] at answer
    omega

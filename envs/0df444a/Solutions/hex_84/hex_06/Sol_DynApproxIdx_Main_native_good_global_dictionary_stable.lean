-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_dictionary_stable
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T08:13:32.42996+00:00
-- url     : https://prove2.me/submissions/3bbc5e60-b8cd-441f-a675-8d70e8d5b376

import Definitions.hex_c8.hex_f3.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryStable
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

open DynApproxIdx.Main
open NativeGoodGlobalDictionaryStable NativeGoodGlobalDictionaryImage NativeRunEditDirectory
open NativeSignatureReachabilityTransport FixedScaleController SignatureArena

theorem solution : NativeGoodGlobalDictionaryStable.Spec := by
  intro w σ B top s d ⟨htop, hcursor, dictionary, vocabulary, hplaced, hmodels, hfloor⟩ hstable
  have hroot : (SignatureArena.observe d).mem (header + 9) =
      (SignatureArena.observe s).mem (header + 9) := by
    have h := hstable.1 (header + 9) (by simp [header])
    simpa [SignatureArena.observe] using congrArg BitVec.toNat h
  have hFrames : NativeSignatureReachabilityTransport.Frames
      (SignatureArena.observe s).mem (SignatureArena.observe d).mem
      (SignatureProvenance.optional (SignatureArena.observe s) (header + 9) dictionary) := by
    intro p hp j hj
    have hpFloor := hfloor p hp
    have hmem := hstable.1 (p + j) (by omega)
    simpa [SignatureArena.observe] using congrArg BitVec.toNat hmem
  have htransport := native_transport_signature_reachable_records.2.2
      B (RangeTree.RAM.cap σ) top B top (header + 9) (header + 9)
      (SignatureArena.observe s) (SignatureArena.observe d) dictionary hplaced
      le_rfl le_rfl hroot hFrames
  have hcursor' : (SignatureArena.observe d).mem (header + 8) = top := by
    have h := hstable.1 (header + 8) (by simp [header])
    simpa [SignatureArena.observe] using (congrArg BitVec.toNat h).trans hcursor
  refine ⟨htop, hcursor', dictionary, vocabulary, htransport.1, hmodels, ?_⟩
  intro i hi
  rw [htransport.2] at hi
  exact hfloor i hi

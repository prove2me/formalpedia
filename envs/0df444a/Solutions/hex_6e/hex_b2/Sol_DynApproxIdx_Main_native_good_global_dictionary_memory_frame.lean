-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_dictionary_memory_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T08:16:53.765614+00:00
-- url     : https://prove2.me/submissions/423b4ae7-45e2-4127-80bd-a237fc66f4d2

import Definitions.hex_40.hex_7b.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryMemoryFrame
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

open DynApproxIdx.Main
open NativeGoodGlobalDictionaryMemoryFrame NativeGoodGlobalDictionaryImage
open NativeSignatureReachabilityTransport FixedScaleController SignatureArena

theorem solution : NativeGoodGlobalDictionaryMemoryFrame.Spec := by
  intro σ B top s d ⟨htop, hcursor, dictionary, vocabulary, hplaced, hmodels, hfloor⟩ hframe
  have hroot : d.mem (header + 9) = s.mem (header + 9) := hframe _ (by simp [header])
  have hFrames : NativeSignatureReachabilityTransport.Frames s.mem d.mem
      (SignatureProvenance.optional s (header + 9) dictionary) := by
    intro p hp j hj
    have hpFloor := hfloor p hp
    exact hframe (p + j) (by omega)
  have htransport := native_transport_signature_reachable_records.2.2
      B (RangeTree.RAM.cap σ) top B top (header + 9) (header + 9)
      s d dictionary hplaced le_rfl le_rfl hroot hFrames
  refine ⟨htop, ?_, dictionary, vocabulary, htransport.1, hmodels, ?_⟩
  · exact (hframe (header + 8) (by simp [header])).trans hcursor
  · intro i hi
    rw [htransport.2] at hi
    exact hfloor i hi

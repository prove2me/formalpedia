-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_dictionary_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T07:05:18.378648+00:00
-- url     : https://prove2.me/submissions/6ed4bc44-52cb-4e3f-95df-aa2ed3f5159c

import Definitions.hex_30.hex_4a.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryImage
import Theorems.hex_15.hex_6e.Thm_DynApproxIdx_Main_native_good_global_dictionary_seed
import Theorems.hex_91.hex_65.Thm_DynApproxIdx_Main_native_good_global_dictionary_edit_transition
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

open DynApproxIdx.Main
open NativeGoodGlobalDictionaryImage NativeGoodGlobalDictionaryEditTransition
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativePatchWindowCommit
open NativeNumericFormation NumericParsePass OrderedNameTable SignatureArena SignatureProvenance
open TemporarySideJournal FixedScaleController RangeTree.RAM

theorem solution : NativeGoodGlobalDictionaryImage.Spec := by
  constructor
  · intro w b power k scale σ z hInit
    rcases native_good_global_dictionary_seed w b power k scale σ z hInit with
      ⟨hCursor, hRoot, hRadix, hPlaced, hModel, hFloor⟩
    refine ⟨?_, hCursor, none, [], hPlaced, hModel, hFloor⟩
    norm_num [FixedScaleController.firstSource, FixedScaleController.directory] <;> omega
  · intro bits σ p wo wn root so sn L' L'' u v hImage hPlanTable hRoot hEmitted hPublished
    rcases hPlanTable with ⟨vocabulary, hPlaced, hModel, hFloor⟩
    let registered := (SignatureArena.observe u).put 50 p.root
    have hFrames : NativeSignatureReachabilityTransport.Frames
        (SignatureArena.observe u).mem registered.mem
        (SignatureProvenance.optional (SignatureArena.observe u)
          (FixedScaleController.header + 9) p.dictionary) := by
      intro i hi k hk
      have hFloorI := hFloor i hi
      have hne : i + k ≠ 50 := by omega
      simp [registered, NatState.put, Function.update_of_ne hne]
    have hRootReg : registered.mem 50 = (SignatureArena.observe u).mem (FixedScaleController.header + 9) := by
      simp [registered, NatState.put, hRoot]
    have hOptionalEq := (native_transport_signature_reachable_records.2.2
      p.radix (RangeTree.RAM.cap σ) p.current.top p.radix p.current.top
      (FixedScaleController.header + 9) 50 (SignatureArena.observe u) registered p.dictionary
      hPlaced le_rfl le_rfl hRootReg hFrames).2
    have hFloorReg : ∀ i ∈ SignatureProvenance.optional registered 50 p.dictionary, 160 ≤ i := by
      intro i hi
      have hiHeader : i ∈ SignatureProvenance.optional (SignatureArena.observe u)
          (FixedScaleController.header + 9) p.dictionary := by
        rw [← hOptionalEq]
        exact hi
      exact hFloor i hiHeader
    have hTransition := native_good_global_dictionary_edit_transition
      σ p wo wn root so sn L' L'' u v hImage.1 hRoot hFloorReg hEmitted hPublished
    rcases hEmitted with ⟨_, _, _, _, _, _, _, hTopField, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have hCursor : (SignatureArena.observe v).mem (FixedScaleController.header + 8) =
        p.current.top + wo + wn := by
      simpa [NativePatchWindowCommit.topField, SignatureArena.observe,
        TemporarySideJournal.observe, FixedScaleController.header] using hTopField
    rcases hTransition with ⟨_, hModel', hPlaced', hFloor'⟩
    have hTopOld : 160 ≤ p.current.top := hImage.1
    refine ⟨by omega, hCursor, ?_⟩
    exact ⟨(pack p.middleTable (p.right.rows p.edges p.current.sides)).2,
      L'', hPlaced', hModel', hFloor'⟩

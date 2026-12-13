-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_dictionary_edit_transition
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T06:51:53.928343+00:00
-- url     : https://prove2.me/submissions/a2be73dc-129f-4532-8c73-273bfb486e78

import Definitions.hex_a1.hex_cc.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryEditTransition
import Theorems.hex_ed.hex_8b.Thm_DynApproxIdx_Main_native_good_global_dictionary_published_floor
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

open DynApproxIdx.Main
open NativeGoodGlobalDictionaryEditTransition NativeGoodGlobalDictionaryPublishedFloor
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativeNumericFormation
open NumericParsePass OrderedNameTable SignatureArena SignatureProvenance
open TemporarySideJournal FixedScaleController NativePatchWindowCommit RangeTree.RAM

theorem solution : NativeGoodGlobalDictionaryEditTransition.Spec := by
  intro bits σ p wo wn root so sn L' L'' u v hTop hRoot hFloor hEmitted hPublished
  rcases hEmitted with ⟨_, _, _, _, _, hModels, _, _, hRootField, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hFloorReg := native_good_global_dictionary_published_floor σ p wo wn root u v hTop hFloor hPublished
  have hHeaderRoot : (SignatureArena.observe v).mem (header + 9) = root := by
    simpa [NativePatchWindowCommit.rootField, TemporarySideJournal.observe,
      SignatureArena.observe, FixedScaleController.header] using hRootField
  have hPublished' := hPublished
  rcases hPublished with ⟨hPlacedReg, _, _⟩
  let table := (pack p.middleTable (p.right.rows p.edges p.current.sides)).2
  let registered := (SignatureArena.observe v).put 50 root
  have hFrames : NativeSignatureReachabilityTransport.Frames registered.mem
      (SignatureArena.observe v).mem (SignatureProvenance.optional registered 50 table) := by
    intro i hi k hk
    have hFloorI := hFloorReg i hi
    have hne : i + k ≠ 50 := by omega
    simp [registered, NatState.put, Function.update_of_ne hne]
  have hPlacedReg' : SignatureArena.optionPlaced p.radix (RangeTree.RAM.cap σ)
      (p.current.top + wo + wn) registered 50 table := by
    simpa [registered, table] using hPlacedReg
  have hTransport := native_transport_signature_reachable_records.2.2
    p.radix (RangeTree.RAM.cap σ) (p.current.top+wo+wn)
    p.radix (p.current.top+wo+wn) 50 (header+9) registered
    (SignatureArena.observe v) table hPlacedReg' le_rfl le_rfl hHeaderRoot hFrames
  have hPlacedHeader : SignatureArena.optionPlaced p.radix (RangeTree.RAM.cap σ)
      (p.current.top + wo + wn) (SignatureArena.observe v) (header + 9) table := by
    simpa [table] using hTransport.1
  have hFloorHeader : ∀ i ∈ SignatureProvenance.optional (SignatureArena.observe v)
      (header + 9) table, 160 ≤ i := by
    intro i hi
    have hiReg : i ∈ SignatureProvenance.optional registered 50 table := by
      rw [← hTransport.2]
      simpa [table] using hi
    exact hFloorReg i hiReg
  refine ⟨?_, ?_, hPlacedHeader, hFloorHeader⟩
  · simpa [NativePatchWindowCommit.rootField] using hRootField
  · change NumericParsePass.models (pack p.middleTable (p.right.rows p.edges p.current.sides)).2 L''
    exact hModels

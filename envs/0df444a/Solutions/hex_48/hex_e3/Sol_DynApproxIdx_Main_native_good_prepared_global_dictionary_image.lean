-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_global_dictionary_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T07:50:27.334574+00:00
-- url     : https://prove2.me/submissions/70812e09-f3ca-430b-93e5-51394b4fb508

import Definitions.hex_55.hex_cf.Def_DynApproxIdx_Main_NativeGoodPreparedGlobalDictionaryImage
import Theorems.hex_f6.hex_3e.Thm_DynApproxIdx_Main_native_good_prepared_global_dictionary_floor
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

open DynApproxIdx.Main
open NativeGoodPreparedGlobalDictionaryImage NativeGoodGlobalDictionaryImage
open NativeGoodPreparedGlobalDictionaryFloor NativePrepareEditPatchBuffers NativePatchWindowLoad
open NativeRunBoundaries NumericParsePass OrderedNameTable SignatureArena SignatureProvenance
open NativeSignatureReachabilityTransport FixedScaleController DualPatchFringes RangeTree.RAM

theorem solution : NativeGoodPreparedGlobalDictionaryImage.Spec := by
  intro σ B R top U s d op i bo bn x dec name before after width side hRadix hImage hU htop hbo hbn hResult
  rcases hImage with ⟨hTopFloor, hCursor, dictionary, vocabulary, hPlaced, hModel, hFloor⟩
  have hResultOrig := hResult
  rcases hResult with ⟨_, _, _, _, _, _, hmem⟩
  have hRootStable : d.mem (header + 9) = s.mem (header + 9) := by
    have hKept : DualPatchFringes.kept U bo bn before.length after.length (header + 9) := by
      refine ⟨by norm_num [FixedScaleController.header], Or.inl (by norm_num [FixedScaleController.header, DualPatchFringes.oldSpan]),
        Or.inl (by norm_num [FixedScaleController.header, DualPatchFringes.scratch]; omega),
        Or.inl (by norm_num [FixedScaleController.header, DualPatchFringes.scratch]; omega), ?_, ?_⟩
      · intro hActive
        dsimp [DualPatchFringes.active] at hActive
        have hBelow : header + 9 < DualPatchFringes.scratch U + 67 := by
          norm_num [FixedScaleController.header, DualPatchFringes.scratch]
          omega
        have hStart : header + 9 < bo - 3 := lt_of_lt_of_le hBelow hbo
        exact (Nat.not_le_of_gt hStart) hActive.1
      · intro hActive
        dsimp [DualPatchFringes.active] at hActive
        have hBelow : header + 9 < DualPatchFringes.scratch U + 67 := by
          norm_num [FixedScaleController.header, DualPatchFringes.scratch]
          omega
        have hStart : header + 9 < bn - 3 := lt_of_lt_of_le hBelow hbn
        exact (Nat.not_le_of_gt hStart) hActive.1
    have hSaved : header + 9 ≠ NativePatchWindowLoad.savedOrigin := by
      norm_num [FixedScaleController.header, NativePatchWindowLoad.savedOrigin]
    exact hmem (header + 9) hKept hSaved
  have hCursorStable : d.mem (header + 8) = s.mem (header + 8) := by
    have hKept : DualPatchFringes.kept U bo bn before.length after.length (header + 8) := by
      refine ⟨by norm_num [FixedScaleController.header], Or.inl (by norm_num [FixedScaleController.header, DualPatchFringes.oldSpan]),
        Or.inl (by norm_num [FixedScaleController.header, DualPatchFringes.scratch]; omega),
        Or.inl (by norm_num [FixedScaleController.header, DualPatchFringes.scratch]; omega), ?_, ?_⟩
      · intro hActive
        dsimp [DualPatchFringes.active] at hActive
        have hBelow : header + 8 < DualPatchFringes.scratch U + 67 := by
          norm_num [FixedScaleController.header, DualPatchFringes.scratch]
          omega
        have hStart : header + 8 < bo - 3 := lt_of_lt_of_le hBelow hbo
        exact (Nat.not_le_of_gt hStart) hActive.1
      · intro hActive
        dsimp [DualPatchFringes.active] at hActive
        have hBelow : header + 8 < DualPatchFringes.scratch U + 67 := by
          norm_num [FixedScaleController.header, DualPatchFringes.scratch]
          omega
        have hStart : header + 8 < bn - 3 := lt_of_lt_of_le hBelow hbn
        exact (Nat.not_le_of_gt hStart) hActive.1
    have hSaved : header + 8 ≠ NativePatchWindowLoad.savedOrigin := by
      norm_num [FixedScaleController.header, NativePatchWindowLoad.savedOrigin]
    exact hmem (header + 8) hKept hSaved
  have hFrames : NativeSignatureReachabilityTransport.Frames s.mem d.mem
      (SignatureProvenance.optional s (header + 9) dictionary) := by
    intro p hp k hk
    cases dictionary with
    | none => simp [SignatureProvenance.optional] at hp
    | some tree =>
      have hPlacedTree : SignatureArena.placed B R top s.mem (s.mem (header + 9))
          (SignatureArena.encode tree) := by
        simpa [hRadix, SignatureArena.optionPlaced] using hPlaced
      have hRecordBound := (native_transport_signature_reachable_records.2.1
        B R top (s.mem (header + 9)) s.mem (SignatureArena.encode tree) hPlacedTree)
      have hpRoot : p ∈ SignatureProvenance.roots s.mem (s.mem (header + 9))
          (SignatureArena.encode tree) := by
        simpa [SignatureProvenance.optional] using hp
      have hpBounds := hRecordBound p hpRoot
      have hpFloor := hFloor p hp
      have hBelow : p + k < DualPatchFringes.scratch U + 67 := by
        unfold DualPatchFringes.scratch
        have : p + k < top := by omega
        omega
      have hKept : DualPatchFringes.kept U bo bn before.length after.length (p+k) := by
        refine ⟨by omega, Or.inr (by norm_num [DualPatchFringes.newSpan]; omega),
          Or.inl (by unfold DualPatchFringes.scratch; omega),
          Or.inl (by unfold DualPatchFringes.scratch; omega), ?_, ?_⟩
        · intro hActive
          dsimp [DualPatchFringes.active] at hActive
          omega
        · intro hActive
          dsimp [DualPatchFringes.active] at hActive
          omega
      have hSaved : p + k ≠ NativePatchWindowLoad.savedOrigin := by
        simp [NativePatchWindowLoad.savedOrigin]
        omega
      exact hmem (p+k) hKept hSaved
  have hPlacedR : optionPlaced B R top s (header + 9) dictionary := by
    simpa [hRadix] using hPlaced
  have hTransport := (native_transport_signature_reachable_records.2.2
    B R top B top (header + 9) (header + 9) s d dictionary hPlacedR
    le_rfl le_rfl hRootStable hFrames)
  have hPlaced' := hTransport.1
  have hOptEqSD := hTransport.2
  have hFloorReg := native_good_prepared_global_dictionary_floor R B top U s d op i bo bn x dec name
    before after width side dictionary hU htop hPlacedR hFloor hbo hbn hResultOrig
  let registered := d.put 50 (d.mem (header + 9))
  have hRegRoot : registered.mem 50 = d.mem (header + 9) := by
    simp [registered, NatState.put]
  have hRegFrames : NativeSignatureReachabilityTransport.Frames d.mem registered.mem
      (SignatureProvenance.optional d (header + 9) dictionary) := by
    intro p hp k hk
    have hpOld : p ∈ SignatureProvenance.optional s (header + 9) dictionary := by
      rw [← hOptEqSD]
      exact hp
    have hpFloor := hFloor p hpOld
    have hne : p + k ≠ 50 := by omega
    simp [registered, NatState.put, Function.update_of_ne hne]
  have hOptEq := (native_transport_signature_reachable_records.2.2
    B R top B top (header + 9) 50 d registered dictionary hPlaced'
    le_rfl le_rfl hRegRoot hRegFrames).2
  have hFloor' : ∀ p ∈ SignatureProvenance.optional d (header + 9) dictionary, 160 ≤ p := by
    intro p hp
    have hpReg : p ∈ SignatureProvenance.optional registered 50 dictionary := by
      rw [hOptEq]
      exact hp
    exact hFloorReg p hpReg
  exact ⟨hTopFloor, by simpa [hCursor] using hCursorStable, dictionary, vocabulary,
    by simpa [hRadix] using hPlaced', hModel, hFloor'⟩

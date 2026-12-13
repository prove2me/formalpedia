-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_image_origin_floor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T05:43:36.517+00:00
-- url     : https://prove2.me/submissions/fee5f0e3-e241-4238-9c5c-209ec9ca901c

import Definitions.hex_59.hex_6e.Def_DynApproxIdx_Main_NativeGoodPreparedImageOriginFloor
import Theorems.hex_a5.hex_71.Thm_DynApproxIdx_Main_native_good_standard_prepared_level_buffers_preserve_image
import Theorems.hex_55.hex_65.Thm_DynApproxIdx_Main_native_parse_levels_image_signature_source_floor
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

open DynApproxIdx.Main FixedScaleController DirectoryParseRepair NativeGoodStandardPreparedLevelBuffersPreserveImage
open NativeParseLevelsNoLetter NativeParseLevelsImageSignatureSourceFloor NativeParseLevels
open NativeGoodPreparedImageOriginFloor NativePrepareEditPatchBuffers
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable
open SignatureArena SignatureProvenance NativeSignatureReachabilityTransport RangeTree.RAM

theorem solution : NativeGoodPreparedImageOriginFloor.Spec := by
  intro R B jobs U H ops arenas hArenas D top rows xs dones decs names s d j op i bo bn root dictionary
    before after w side image hj high hD hU htop hbo hbn hResult hDictionary hRoot
  have preserved := native_good_standard_prepared_level_buffers_preserve_image
    R B jobs U H ops arenas hArenas D top rows xs dones decs names s d j op i bo bn before after
    w side image hj high hD hU htop hbo hbn hResult
  have imageFloor := native_parse_levels_image_signature_source_floor
    ops arenas D H top U rows xs dones decs names d preserved.1.1 high j hj
  have imageLevel := preserved.1.1.levels j hj
  rcases imageLevel with ⟨_, _, _, _, _, _, _, _, _, _, placed, _, _, _, _⟩
  have hMin : 160 ≤ minSource D H := by
    unfold minSource
    omega
  let d' := d.put 50 root
  have hRoot' : d'.mem 50 = d.mem (rowAddress D j) := by
    dsimp [d']
    simpa [NatState.put] using hRoot
  have hFrames : NativeSignatureReachabilityTransport.Frames d.mem d'.mem
      (SignatureProvenance.optional d (rowAddress D j) (xs j)) := by
    intro p hp k hk
    have hpFloor := imageFloor p hp
    have hne : p + k ≠ 50 := by omega
    simp [d', NatState.put, Function.update_of_ne hne]
  have sameNodes := (native_transport_signature_reachable_records.2.2
    (arenaAt ops arenas j).B (arenaAt ops arenas j).R top
    (arenaAt ops arenas j).B top (rowAddress D j) 50 d d' (xs j)
    placed le_rfl le_rfl hRoot' hFrames).2
  intro p hp
  have hpImage : p ∈ SignatureProvenance.optional d (rowAddress D j) (xs j) := by
    simpa [d', hDictionary, sameNodes] using hp
  have hFloor := imageFloor p hpImage
  exact le_trans hMin hFloor

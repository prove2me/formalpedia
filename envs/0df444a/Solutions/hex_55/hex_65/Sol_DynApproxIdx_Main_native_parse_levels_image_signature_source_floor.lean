-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_image_signature_source_floor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T05:34:35.383763+00:00
-- url     : https://prove2.me/submissions/0f429139-c401-406e-a004-2fd280189ae3

import Definitions.hex_e8.hex_07.Def_DynApproxIdx_Main_NativeParseLevelsImageSignatureSourceFloor
import Theorems.hex_6a.hex_28.Thm_DynApproxIdx_Main_native_tree_nodes_placed

open DynApproxIdx.Main FixedScaleController DirectoryParseRepair NativeParseLevels NativeTreeNodesDone
open NativeParseLevelsImageSignatureSourceFloor SignatureArena SignatureProvenance
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable RangeTree.RAM

theorem solution : NativeParseLevelsImageSignatureSourceFloor.Spec := by
  intro ops arenas D H top U rows xs dones decs names s image high j hj p hp
  let a := arenaAt ops arenas j
  let done := doneAt ops dones j
  rcases image.levels j hj with
    ⟨_, _, _, _, _, _, _, _, _, _, placed, healthy, rootReady, _, _⟩
  have hDone : p ∈ done :=
    native_tree_nodes_placed (NativeParseInfo.kind (ops j)) a top done s
      (rowAddress D j) (xs j) healthy rootReady placed p hp
  exact high (NativeParseInfo.kind (ops j)) p hDone

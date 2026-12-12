-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepared_old_patch_ready
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T21:47:11.09563+00:00
-- url     : https://prove2.me/submissions/f5f2352c-c00f-49f6-ad8a-984cbea0aad3

import Definitions.hex_75.hex_fe.Def_DynApproxIdx_Main_NativePreparedOldPatchReady
import Theorems.hex_26.hex_91.Thm_DynApproxIdx_Main_native_prepared_patch_window_inputs

open DynApproxIdx.Main
open NativePreparedOldPatchReady NativePreparedPatchWindowInputs NativePrepareEditPatchBuffers
open NativeExecutePatchPair NativePatchWindowLoad NativeNumericFormation NativeEditFringes
open NativeRunBoundaries NumericParsePass OrderedNameTable SignatureArena

theorem solution : NativePreparedOldPatchReady.Spec := by
  intro σ R op U i bo bn t dec name before after oldText newText w side bits s d hresult
  intro B top root oldLast newLast oldSrc newSrc mode L S left right e x
  intro pre suf hLower hUpper hMode hLeftEdge hRightEdge hSideEdge hIds hText hMiddle hSource hLimit hR hTop hSrc
    hOldLayout hNewLayout hModels hSpells hLeft hRight hWidth hSide
  have hInputs := native_prepared_patch_window_inputs op U i bo bn t dec name before after w side
    (SignatureArena.observe s) (SignatureArena.observe d)
    hresult R B top root oldLast newLast oldSrc newSrc mode L
    (by simpa [hLower, hUpper] using hOldLayout)
    (by simpa [hLower, hUpper] using hNewLayout)
  rcases hInputs with ⟨hOldInput, _⟩
  refine ⟨by simpa [hSource] using hSrc, hTop, ?_, hModels, ?_, ?_, ?_, hWidth, ?_⟩
  · simpa [hR, hMode, hLower, hUpper, hIds, hMiddle, hSource, hLimit] using hOldInput
  · simpa [hIds, hText] using hSpells
  · simpa [hLeftEdge] using hLeft
  · simpa [hRightEdge] using hRight
  · simpa [hMode, hSideEdge] using hSide

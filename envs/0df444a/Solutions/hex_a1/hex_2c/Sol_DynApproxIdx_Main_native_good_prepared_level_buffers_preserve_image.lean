-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_level_buffers_preserve_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T21:16:37.736099+00:00
-- url     : https://prove2.me/submissions/78c903bc-8af3-4d15-b268-2a0a8459448e

import Definitions.hex_36.hex_3c.Def_DynApproxIdx_Main_NativeGoodPreparedLevelBuffersPreserveImage
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame

open DynApproxIdx.Main
open FixedScaleController DirectoryParseRepair NativeParseLevels NativeParseLevelsNoLetter
open NativeParseLevelsNoLetterFrame NativeGoodPreparedLevelBuffersPreserveImage
open NativePrepareEditPatchBuffers NativeMeasuredSplice MeasuredSpliceCompanion
open OrderedNameTable DualPatchFringes NativeEditFringes RangeTree.RAM
open NativeNumericFormation (Pass)

theorem solution : NativeGoodPreparedLevelBuffersPreserveImage.Spec := by
  intro ops arenas D H top U rows xs dones decs names s d j op i bo bn before after w side
  intro image hj hhigh hD hU htop hcomp hbo hbn hresult
  rcases hresult with ⟨_, _, _, _, _, _, hmem⟩
  have hbo' := hbo
  have hbn' := hbn
  unfold scratch at hbo' hbn'
  have directoryFrame : ∀ c, D ≤ c → c < top → d.mem c = s.mem c := by
    intro c hcD hctop
    have hkept : kept U bo bn before.length after.length c := by
      refine ⟨by omega, Or.inr (by norm_num [DualPatchFringes.newSpan]; omega),
        Or.inl (by unfold scratch; omega), Or.inl (by unfold scratch; omega), ?_, ?_⟩
      · intro hactive
        dsimp [active] at hactive
        omega
      · intro hactive
        dsimp [active] at hactive
        omega
    have hneq : c ≠ NativePatchWindowLoad.savedOrigin := by
      simp [NativePatchWindowLoad.savedOrigin]
      omega
    exact hmem c hkept hneq
  have companionFrame : ∀ l < H, ∀ q < (arenaAt ops arenas l).limit, ∀ k < 32,
      d.mem (base (arenaAt ops arenas l).C q + k) =
        s.mem (base (arenaAt ops arenas l).C q + k) := by
    intro l hl q hq k hk
    rcases hcomp l hl q hq k hk with ⟨hlow, hhigh'⟩
    let c := base (arenaAt ops arenas l).C q + k
    have hlow' : U ≤ c := by simpa [c] using hlow
    have hhigh'' : c < scratch U + 26 := by simpa [c] using hhigh'
    have hkept : kept U bo bn before.length after.length c := by
      refine ⟨by omega, Or.inr (by norm_num [DualPatchFringes.newSpan]; omega),
        Or.inl hhigh'', Or.inl (by unfold scratch at hhigh'' ⊢; omega), ?_, ?_⟩
      · intro hactive
        dsimp [active] at hactive
        omega
      · intro hactive
        dsimp [active] at hactive
        omega
    have hneq : c ≠ NativePatchWindowLoad.savedOrigin := by
      simp [c, NativePatchWindowLoad.savedOrigin]
      omega
    exact hmem c hkept hneq
  exact native_parse_levels_no_letter_frame ops arenas D H top U rows xs dones decs names s d
    image hhigh directoryFrame companionFrame

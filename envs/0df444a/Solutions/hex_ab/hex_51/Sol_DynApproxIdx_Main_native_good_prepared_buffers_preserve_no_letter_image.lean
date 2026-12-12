-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_buffers_preserve_no_letter_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T17:39:20.996262+00:00
-- url     : https://prove2.me/submissions/79a167ea-4287-4364-981e-f061e93202b2

import Definitions.hex_99.hex_3f.Def_DynApproxIdx_Main_NativeGoodPreparedBuffersPreserveNoLetterImage
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame

open DynApproxIdx.Main
open DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.NativeParseLevels
open DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevelsNoLetterFrame
open DynApproxIdx.Main.NativeGoodPreparedBuffersPreserveNoLetterImage
open DynApproxIdx.Main.NativePrepareEditPatchBuffers DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.NativeEditFringes DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (Pass)

theorem solution : DynApproxIdx.Main.NativeGoodPreparedBuffersPreserveNoLetterImage.Spec := by
  intro ops arenas D H top U rows xs dones decs names s d op i bo bn before after w side
  intro image hhigh hD hU htop hcomp hbo hbn hresult
  rcases hresult with ⟨_, _, _, _, _, _, hmem⟩
  have lowLimit : U < scratch U + 26 := by unfold scratch; omega
  have directoryFrame : ∀ c, D ≤ c → c < top → d.mem c = s.mem c := by
    intro c hcD hctop
    have hlow : c < scratch U + 26 := by unfold scratch; omega
    have hkept : kept U bo bn before.length after.length c := by
      refine ⟨by omega, Or.inr (by norm_num [DualPatchFringes.newSpan]; omega),
        Or.inl hlow, Or.inl (by unfold scratch; omega), ?_, ?_⟩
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
    have hlow := (hcomp l hl q hq k hk).2
    have hlarge := (hcomp l hl q hq k hk).1
    let c := base (arenaAt ops arenas l).C q + k
    have hlarge' : U ≤ c := by simpa [c] using hlarge
    have hlow' : c < scratch U + 26 := by simpa [c] using hlow
    have hkept : kept U bo bn before.length after.length c := by
      refine ⟨by omega, Or.inr (by norm_num [DualPatchFringes.newSpan]; omega),
        Or.inl hlow', Or.inl (by unfold scratch at hlow' ⊢; omega), ?_, ?_⟩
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


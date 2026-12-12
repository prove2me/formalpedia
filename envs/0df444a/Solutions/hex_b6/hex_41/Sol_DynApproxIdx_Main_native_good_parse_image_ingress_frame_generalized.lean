-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_parse_image_ingress_frame_generalized
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T15:58:58.97709+00:00
-- url     : https://prove2.me/submissions/454acc98-b8c3-41b7-9e63-361f3b729e97

import Definitions.hex_c6.hex_2c.Def_DynApproxIdx_Main_NativeGoodParseImageIngressFrameGeneralized
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame

open DynApproxIdx.Main
open NativeGoodParseImageIngressFrameGeneralized NativeGoodEditIngressProgram
open NativeParseLevelsNoLetterFrame NativeParseLevelsNoLetter NativeParseLevels NativeMeasuredSplice
open DirectoryParseRepair MeasuredSpliceCompanion
open NativeNumericFormation (Pass)
open FixedScaleController (PassRow)
open RangeTree.RAM

private theorem ingress_mem_high {R setupU inv : ℕ} (s d : NatState)
    (h : BEval R (NativeGoodEditIngressProgram.program setupU inv) s 5 d) :
    ∀ j, 160 ≤ j → d.mem j = s.mem j := by
  intro j hj
  unfold NativeGoodEditIngressProgram.program at h
  obtain ⟨n, h⟩ : ∃ n, BEval R
      (Cmd.seq (.store (.lit NativeRejectedHardQuery.flagCell) 1)
        (Cmd.seq (.set 48 (.lit inv))
          (Cmd.seq (.set 47 (.lit (NativeEnterRejectedMode.width setupU)))
            (Cmd.seq (.set 58 (.lit (NativeEnterRejectedMode.middle setupU)))
              (.set 59 (.lit (NativeEnterRejectedMode.descriptor setupU))))))) s n d :=
    ⟨5, h⟩
  cases h with
  | seq h0 h =>
    cases h with
    | seq h1 h =>
      cases h with
      | seq h2 h =>
        cases h with
        | seq h3 h4 =>
          cases h4 with
          | set h4 =>
            cases h0
            cases h1
            cases h2
            cases h3
            have hf : j ≠ NativeRejectedHardQuery.flagCell := by
              unfold NativeRejectedHardQuery.flagCell FixedScaleController.header
              omega
            have h48 : j ≠ 48 := by omega
            have h47 : j ≠ 47 := by omega
            have h58 : j ≠ 58 := by omega
            have h59 : j ≠ 59 := by omega
            have hf' : j ≠ Expr.eval s.mem (Expr.lit NativeRejectedHardQuery.flagCell) := by
              simpa [Expr.eval] using hf
            simp [NatState.put, hf', h48, h47, h58, h59]

theorem solution : NativeGoodParseImageIngressFrameGeneralized.Spec := by
  intro R parseU setupU inv ops arenas D H top rows xs dones decs names s d image hU high run
  apply native_parse_levels_no_letter_frame ops arenas D H top parseU rows xs dones decs names s d
    image high
  · intro c hcD hctop
    have hD : 160 ≤ D := image.1.1.directory
    exact ingress_mem_high s d run c (by omega)
  · intro l hl q hq k hk
    obtain ⟨enough, cap, lim, height, extent, gap, plane, upper, bottom,
      stored, dictionary, tree, ready, measured, faithful⟩ := image.1.1.levels l hl
    have cLow : parseU ≤ (arenaAt ops arenas l).C := by exact lim ▸ enough.2.2.1
    have haddr : 160 ≤ base (arenaAt ops arenas l).C q + k := by
      unfold base
      omega
    exact ingress_mem_high s d run _ haddr


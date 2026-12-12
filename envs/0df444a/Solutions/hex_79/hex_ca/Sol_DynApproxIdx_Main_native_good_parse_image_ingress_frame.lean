-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_parse_image_ingress_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T15:36:20.725104+00:00
-- url     : https://prove2.me/submissions/1f393b18-c118-4bcc-a0ff-e98a638a24ca

import Definitions.hex_38.hex_30.Def_DynApproxIdx_Main_NativeGoodParseImageIngressFrame
import Theorems.hex_b7.hex_fa.Thm_DynApproxIdx_Main_native_parse_levels_frame
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame

open DynApproxIdx.Main
open NativeGoodParseImageIngressFrame NativeGoodEditIngressProgram NativeParseLevelsNoLetterFrame
open NativeParseLevelsNoLetter NativeParseLevels NativeMeasuredSplice
open DirectoryParseRepair MeasuredSpliceCompanion
open NativeNumericFormation (Pass)
open FixedScaleController (PassRow)
open NativeRejectedHardQuery (flagCell)
open RangeTree.RAM

private theorem ingress_mem_high {R U inv : ℕ} (s d : NatState)
    (h : BEval R (NativeGoodEditIngressProgram.program U inv) s 5 d) :
    ∀ j, 160 ≤ j → d.mem j = s.mem j := by
  intro j hj
  unfold NativeGoodEditIngressProgram.program at h
  obtain ⟨n, h⟩ : ∃ n, BEval R
      (Cmd.seq (.store (.lit flagCell) 1)
        (Cmd.seq (.set 48 (.lit inv))
          (Cmd.seq (.set 47 (.lit (NativeEnterRejectedMode.width U)))
            (Cmd.seq (.set 58 (.lit (NativeEnterRejectedMode.middle U)))
              (.set 59 (.lit (NativeEnterRejectedMode.descriptor U))))))) s n d :=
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
            have hf : j ≠ flagCell := by
              unfold flagCell FixedScaleController.header
              omega
            have h48 : j ≠ 48 := by omega
            have h47 : j ≠ 47 := by omega
            have h58 : j ≠ 58 := by omega
            have h59 : j ≠ 59 := by omega
            have hf' : j ≠ Expr.eval s.mem (Expr.lit flagCell) := by
              simpa [Expr.eval] using hf
            simp [NatState.put, hf', h48, h47, h58, h59]

theorem solution : NativeGoodParseImageIngressFrame.Spec := by
  intro R U inv ops arenas D H top rows xs dones decs names s d image hU high run
  apply native_parse_levels_no_letter_frame ops arenas D H top U rows xs dones decs names s d
    image high
  · intro c hcD hctop
    have hD : 160 ≤ D := image.1.1.directory
    exact ingress_mem_high s d run c (by omega)
  · intro l hl q hq k hk
    obtain ⟨enough, cap, lim, height, extent, gap, plane, upper, bottom,
      stored, dictionary, tree, ready, measured, faithful⟩ := image.1.1.levels l hl
    have cLow : U ≤ (arenaAt ops arenas l).C := by
      exact lim ▸ enough.2.2.1
    have haddr : 160 ≤ base (arenaAt ops arenas l).C q + k := by
      unfold base
      have cLow : U ≤ (arenaAt ops arenas l).C := by
        exact lim ▸ enough.2.2.1
      omega
    exact ingress_mem_high s d run _ haddr


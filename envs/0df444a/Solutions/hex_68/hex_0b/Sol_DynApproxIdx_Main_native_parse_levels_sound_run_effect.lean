-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_sound_run_effect
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T16:02:08.479108+00:00
-- url     : https://prove2.me/submissions/b532f7c6-dd6c-4637-ac26-4b5720f73196

import Definitions.hex_17.hex_c5.Def_DynApproxIdx_Main_NativeParseLevelsSoundRunEffect
import Theorems.hex_e9.hex_a2.Thm_DynApproxIdx_Main_native_parse_levels_run_effect
import Theorems.hex_54.hex_a4.Thm_DynApproxIdx_Main_native_parse_levels_sound

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsSoundRunEffect
open DynApproxIdx.Main.NativeParseLevelsSoundAdvance
open DynApproxIdx.Main.NativeParseLevelsSound
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeParseLevelsRunEffect
open DynApproxIdx.Main.NativeRunEditDirectory (Context)
open DynApproxIdx.Main.NativeRunEditDirectoryOrigin (Effect)
open DynApproxIdx.Main.NativeExecuteEditLayerFramed (Frame)
open DynApproxIdx.Main.NativeExecuteEditLayer (Outcome)
open DynApproxIdx.Main.NativeParseLevels (Image)
open DynApproxIdx.Main.NativeParseLevelsKeep (Separated)
open DynApproxIdx.Main.NativeParseLevelsAdvance
open DynApproxIdx.Main.DirectoryParseRepair (highReady minSource)
open DynApproxIdx.Main.NativeSelectEditPass
open DynApproxIdx.Main.FixedScaleController (observe)

theorem solution : NativeParseLevelsSoundRunEffect.Spec := by
  intro w K N p W cache c d ops arenas D H U rows xs dones decs names j hi dec name
    hImage hj layout hOriginal effect
  rcases hImage with ⟨hParse, hSound⟩
  obtain ⟨scan, execution, wo, wn, words, root, so, sn, L', L'', u, v, start, beforeCommit,
      commitOut, done, hScan, hOutcome, hFrame, hNextImage, hHigh⟩ :=
    native_parse_levels_run_effect w K N p W cache c d ops arenas D H U rows xs dones decs names
      j hi dec name hParse layout effect
  have hSound' := native_parse_levels_sound H xs j p hSound hj hOriginal
  have hResult : (p.update wo wn).result = p.current.result := by
    simp [Plan.update, NativeFinishEditPatch.RowUpdate.result]
  have hFamilyNext : Family H (Function.update xs j (p.update wo wn).result) := by
    simpa [hResult] using hSound'
  exact ⟨scan, execution, wo, wn, words, root, so, sn, L', L'', u, v, start, beforeCommit,
    commitOut, done, hScan, hOutcome, hFrame, ⟨hNextImage, hFamilyNext⟩, hHigh⟩

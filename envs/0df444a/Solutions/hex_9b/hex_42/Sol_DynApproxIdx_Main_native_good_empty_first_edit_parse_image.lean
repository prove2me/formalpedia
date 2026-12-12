-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_empty_first_edit_parse_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T16:03:54.439154+00:00
-- url     : https://prove2.me/submissions/5de6c397-05c7-4e65-bc9d-5167ab0603b1

import Definitions.hex_0d.hex_65.Def_DynApproxIdx_Main_NativeGoodEmptyFirstEditParseImage
import Theorems.hex_22.hex_bd.Thm_DynApproxIdx_Main_native_good_parse_image_header_update_frame
import Theorems.hex_33.hex_27.Thm_DynApproxIdx_Main_native_good_parse_image_memory_frame
import Theorems.hex_b3.hex_cf.Thm_DynApproxIdx_Main_native_good_parse_image_pointer_frame
import Theorems.hex_b6.hex_41.Thm_DynApproxIdx_Main_native_good_parse_image_ingress_frame_generalized
import Theorems.hex_19.hex_c2.Thm_DynApproxIdx_Main_native_good_prepared_parse_frame_standard_application

open DynApproxIdx.Main
open NativeGoodEmptyFirstEditParseImage NativeGoodParseImageHeaderUpdateFrame
open NativeGoodParseImageMemoryFrame NativeGoodParseImagePointerFrame
open NativeGoodParseImageIngressFrameGeneralized
open NativeGoodPreparedParseFrameStandardApplication NativeParseLevelsNoLetter NativeParseLevels
open NativeParseLevelsInit NativeLetterIngress NativeStartEditDirectory NativeMeasuredSplice
open DirectoryParseRepair MeasuredSpliceCompanion
open NativeNumericFormation (Pass)
open FixedScaleController (PassRow header)
open NativeEnterRejectedMode (width middle descriptor)
open NativeRejectedHardQuery (flagCell)
open DualPatchFringes (oldMiddle newMiddle)
open NativeGoodEmptyLiveSeed (seed)
open RangeTree.RAM

private theorem seed_frame {U inv B top : ℕ} (s d : NatState)
    (h : d = seed U inv B top s) :
    ∀ j, 160 ≤ j → d.mem j = s.mem j := by
  intro j hj
  subst d
  have h136 : j ≠ 136 := by omega
  have h137 : j ≠ 137 := by omega
  have h138 : j ≠ 138 := by omega
  have h141 : j ≠ 141 := by omega
  have h142 : j ≠ 142 := by omega
  have h143 : j ≠ 143 := by omega
  have h144 : j ≠ 144 := by omega
  have h145 : j ≠ 145 := by omega
  have h146 : j ≠ 146 := by omega
  have h147 : j ≠ 147 := by omega
  have h148 : j ≠ 148 := by omega
  simp [seed, NatState.put, h136, h137, h138, h141, h142, h143, h144, h145, h146, h147, h148]

theorem solution : NativeGoodEmptyFirstEditParseImage.Spec := by
  intro R B jobs parseU H ops arenas D parseTop rows xs dones decs names initial high
    fallbackU inv top i e s0 raw final words L' image hParseU hStd hTop hGap hInv hH ingress prepared
  have imageHeader := native_good_parse_image_header_update_frame ops arenas D H parseTop parseU
    rows xs dones decs names initial fallbackU image hParseU high
  let headerState := initial.put (header + 7) fallbackU
  have headerEq : headerState = initial.put (header + 7) fallbackU := rfl
  let seedState := seed fallbackU inv B top headerState
  have seedImage : ImageWithNoLetter ops arenas D H parseTop parseU rows xs dones decs names seedState := by
    apply native_good_parse_image_memory_frame ops arenas D H parseTop parseU rows xs dones decs names
      headerState seedState imageHeader high
    · intro c hcD hcTop
      have hD : 160 ≤ D := imageHeader.1.1.directory
      exact seed_frame headerState seedState rfl c (by omega)
    · intro l hl q hq k hk
      obtain ⟨enough, cap, lim, height, extent, gap, plane, upper, bottom,
        stored, dictionary, tree, ready, measured, faithful⟩ := imageHeader.1.1.levels l hl
      have cLow : parseU ≤ (arenaAt ops arenas l).C := by exact lim ▸ enough.2.2.1
      have haddr : 160 ≤ base (arenaAt ops arenas l).C q + k := by
        unfold base
        omega
      exact seed_frame headerState seedState rfl _ haddr
  have imagePointer := native_good_parse_image_pointer_frame ops arenas D H parseTop parseU rows xs
    dones decs names seedState
    (((seedState.put oldMiddle (middle fallbackU)).put newMiddle (middle fallbackU)))
    seedImage hParseU high (by
      intro j hOld hNew
      simp [NatState.put, hOld, hNew])
  have imageIngress := native_good_parse_image_ingress_frame_generalized R parseU fallbackU inv ops arenas D H
    parseTop rows xs dones decs names
    (((seedState.put oldMiddle (middle fallbackU)).put newMiddle (middle fallbackU))) s0
    imagePointer hParseU high ingress
  exact native_good_prepared_parse_frame_standard_application R B jobs parseU H ops arenas D
    parseTop rows xs dones decs names s0 raw final high top fallbackU (width fallbackU)
    (middle fallbackU) (middle fallbackU) (descriptor fallbackU) inv i
    (none : OrderedNameTable.Table) [] L' e [] words imageIngress hH prepared hStd hParseU hTop
    hGap hInv rfl rfl rfl rfl

-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_first_edit_standard_parse_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T15:42:38.024179+00:00
-- url     : https://prove2.me/submissions/751d259c-e0ec-4b5c-831e-54e293c83336

import Definitions.hex_89.hex_8a.Def_DynApproxIdx_Main_NativeGoodFirstEditStandardParseImage
import Theorems.hex_79.hex_ca.Thm_DynApproxIdx_Main_native_good_parse_image_ingress_frame
import Theorems.hex_19.hex_c2.Thm_DynApproxIdx_Main_native_good_prepared_parse_frame_standard_application

open DynApproxIdx.Main
open NativeGoodFirstEditStandardParseImage NativeGoodParseImageIngressFrame
open NativeGoodPreparedParseFrameStandardApplication NativeParseLevelsNoLetter
open NativeParseLevelsInit NativeLetterIngress NativeStartEditDirectory
open DirectoryParseRepair NativeNumericFormation
open FixedScaleController (PassRow)
open RangeTree.RAM

theorem solution : NativeGoodFirstEditStandardParseImage.Spec := by
  intro R inv B jobs U H ops arenas D parseTop rows xs dones decs names initial setup raw final high
    top fwU wb bo bn row rb i t L L' e T words image hU ingress prepared hStd hH htop hgap hrb
    hwb hbo hbn hrow
  have afterSetup := native_good_parse_image_ingress_frame R U inv ops arenas D H parseTop
    rows xs dones decs names initial setup image hU high ingress
  exact native_good_prepared_parse_frame_standard_application R B jobs U H ops arenas D
    parseTop rows xs dones decs names setup raw final high top fwU wb bo bn row rb i t L L' e T
    words afterSetup hH prepared hStd hU htop hgap hrb hwb hbo hbn hrow

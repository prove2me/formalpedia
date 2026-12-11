-- Prove2me | solution 1 for DynApproxIdx.Main.native_faithful_numeric_output
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T14:04:25.729754+00:00
-- url     : https://prove2.me/submissions/28a2f759-aef2-4a8b-a317-363238624aca

import Definitions.hex_41.hex_00.Def_DynApproxIdx_Main_NativeFaithfulNumericOutput
import Theorems.hex_67.hex_c8.Thm_DynApproxIdx_Main_native_faithful_packed_rows
import Theorems.hex_46.hex_3c.Thm_DynApproxIdx_Main_native_parse_items_decode

open DynApproxIdx.Main DynApproxIdx.Main.NativeFaithfulNumericOutput
open DynApproxIdx.Main.NumericParsePass (spells pack)
open DynApproxIdx.Main.NativeNumericFormation (Pass items)
open DynApproxIdx.Main.NativeInternedParsePass (symbols)
open DynApproxIdx.Main.NativeFaithfulPackedRows (Spec)
open DynApproxIdx.Main.NativeParseItemsDecode (Spec)
open DynApproxIdx.Main.NativeFaithfulExtend (vocDec vocName)
open DynApproxIdx.Main.NativeFaithfulEntries (leafOK)
open DynApproxIdx.Main.NativeReplacementTree (namedRows entry)

 theorem solution : NativeFaithfulNumericOutput.Spec := by
  intro op L L' t S side ids ss width nd nd' pre spellIn test modelsOut spellOut widthGood sideGood
  intro r hr
  have semantic := native_parse_items_decode (NativeParseInfo.kind op) L S side ids ss nd spellIn test
  exact native_faithful_packed_rows op L L' t (items (NativeParseInfo.kind op) side ids)
    (symbols (NativeParseInfo.kind op) S ss) width side nd nd' pre semantic spellOut widthGood sideGood r hr

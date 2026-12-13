-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_no_letter_empty_map_change
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T14:25:55.56379+00:00
-- url     : https://prove2.me/submissions/4d2ac3d2-e502-48eb-9b2e-d495486a76f2

import Definitions.hex_3a.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterEmptyMapChange

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsNoLetterEmptyMapChange
open DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeParseLevelsSoundAdvance
open DynApproxIdx.Main.NativeParseLevels
open DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.NativeFaithfulExtend

theorem solution : NativeParseLevelsNoLetterEmptyMapChange.Spec := by
  intro ops arenas D H top U rows dones decs names s himage
  rcases himage with ⟨⟨himage, hfamily⟩, hnoletter⟩
  rcases himage with ⟨hdirectory, hsource, hlevels⟩
  refine ⟨⟨⟨hdirectory, hsource, ?_⟩, hfamily⟩, hnoletter⟩
  intro j hj
  simpa [Function.comp] using hlevels j hj

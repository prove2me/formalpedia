-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_plan_seed
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T16:32:02.264542+00:00
-- url     : https://prove2.me/submissions/f713721f-cca3-4349-a388-2a5219b23c64

import Definitions.hex_e1.hex_6e.Def_DynApproxIdx_Main_NativeParseLevelsPlanSeed
import Theorems.hex_37.hex_11.Thm_DynApproxIdx_Main_native_parse_levels_aligned_plan

theorem solution : DynApproxIdx.Main.NativeParseLevelsPlanSeed.Spec := by
  intro ops arenas D H top U rows xs dones decs names imageState j op a q row x i n width side rs old state
    radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary edit
    image hinput hj hop harena hrow hx hold hdecode hcut hbeforeTokens hafterTokens hbeforeLen hn hrows
  let p := DynApproxIdx.Main.NativeParseLevelsPlanSeed.make op a j H D top U row x i n width side rs old
    radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary
  have hop' : p.op = ops j := by simp [p, DynApproxIdx.Main.NativeParseLevelsPlanSeed.make, hop]
  have horiginal : p.current.original = xs j := by simp [p, DynApproxIdx.Main.NativeParseLevelsPlanSeed.make, hx]
  have hdecode' : p.decode = decs j := by simp [p, DynApproxIdx.Main.NativeParseLevelsPlanSeed.make, hdecode]
  have hcut' : p.current.cut = edit.start := by simp [p, DynApproxIdx.Main.NativeParseLevelsPlanSeed.make, hcut]
  have hbefore' : p.beforeTokens = edit.old := by simp [p, DynApproxIdx.Main.NativeParseLevelsPlanSeed.make, hbeforeTokens]
  have hafter' : p.afterTokens = edit.new := by simp [p, DynApproxIdx.Main.NativeParseLevelsPlanSeed.make, hafterTokens]
  have hbeforeLen' : p.before.length = edit.old.length := by simpa [p, DynApproxIdx.Main.NativeParseLevelsPlanSeed.make] using hbeforeLen
  have hremove : p.current.remove = edit.old.length := by simp [p, DynApproxIdx.Main.NativeParseLevelsPlanSeed.make, hn]
  have hrows' : p.current.rows.map (fun r => p.decode r.2) = edit.new := by
    simpa [p, DynApproxIdx.Main.NativeParseLevelsPlanSeed.make, hdecode] using hrows
  have haligned := DynApproxIdx.Main.native_parse_levels_aligned_plan ops arenas D H top U rows xs dones decs names imageState
    j p edit image hj hop' horiginal hdecode' hcut' hbefore' hafter' hbeforeLen' hremove hrows'
  have hrunnable : DynApproxIdx.Main.DirectoryParseRepair.Input (DynApproxIdx.Main.NativeParseInfo.kind p.op)
      p.current.arena p.current.pass p.current.layers p.current.table p.current.top p.current.U q p.current.row
      p.current.original p.current.cut p.current.remove p.current.widths p.current.sides p.current.rows p.current.old state := by
    simpa [p, DynApproxIdx.Main.NativeParseLevelsPlanSeed.make] using hinput
  refine ⟨p, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdecode', hop', haligned, hrunnable⟩ <;>
    simp [p, DynApproxIdx.Main.NativeParseLevelsPlanSeed.make, harena, hrow, hx, hold]

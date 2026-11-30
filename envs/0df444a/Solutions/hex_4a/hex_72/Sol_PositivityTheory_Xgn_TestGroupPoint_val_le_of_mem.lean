-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.val_le_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:29:39.196155+00:00
-- url     : https://prove2.me/submissions/2549f4ad-0fd6-4d16-85d7-0a371b7e1462

import Mathlib
import Definitions.hex_61.hex_89.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MulMemPInt
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR PositivityTheory.HtPt.Ra
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C] {I : Type} [Fintype I] [DecidableEq I]
omit [IsAlgClosed C] [CharZero C] [Fact p.Prime]
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (hv : v.Integers R) {r : R} (hr : r ∈ Ideal.span {(p : R)}) :
    v (algebraMap R C r) ≤ v (p : C) := by
  have := hv.le_of_dvd (Ideal.mem_span_singleton.1 hr)
  rwa [map_natCast] at this
end PositivityTheory.Xgn.TestGroupPoint

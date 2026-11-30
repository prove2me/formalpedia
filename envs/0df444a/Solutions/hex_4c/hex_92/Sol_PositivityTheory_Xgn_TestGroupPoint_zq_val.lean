-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.zq_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:31:33.156668+00:00
-- url     : https://prove2.me/submissions/63bf9528-d0f8-4d2e-a922-6c93169694b3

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
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (a : ZMod p) : zq p R a = Ideal.Quotient.mk _ (a.val : R) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [map_natCast, map_natCast]
end PositivityTheory.Xgn.TestGroupPoint

-- Prove2me | solution 1 for GlobalTheory.T.boundary_complement_open_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:09:57.704731+00:00
-- url     : https://prove2.me/submissions/2aafc3e7-af10-427a-8424-75dd6ec8c1f3

import Mathlib
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryComplementOpenDense
import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_8a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryComplementOpenDenseStatement
import Theorems.hex_05.hex_ce.Thm_GlobalTheory_SectionZero_isOpen_and_dense_opn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : ℕ) (Y : Type) [TopologicalSpace Y] (A : ReciprocityTheory.AnForm.M.FinHolAtlas D Y) (L : ReciprocityTheory.AnForm.M.LocPot Y) (s : Y → Y → ℂ) (m : ℕ) (W : Fin m → Set Y), GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.IsBoundary A L s W → IsOpen (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s) ∧ Dense (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s) := by
  first | exact @GlobalTheory.SectionZero.isOpen_and_dense_opn | exact GlobalTheory.SectionZero.isOpen_and_dense_opn | (intros; apply GlobalTheory.SectionZero.isOpen_and_dense_opn <;> assumption)
end _root_.GlobalTheory.T

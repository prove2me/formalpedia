-- Prove2me | solution 1 for GlobalTheory.T.card_crossing_set_eq_grassmannian_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:29:16.006282+00:00
-- url     : https://prove2.me/submissions/cfd07766-c8fd-4202-86b5-ab6295f1d33a

import Mathlib
import Definitions.hex_38.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDim
import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_3e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDimStatement
import Theorems.hex_bc.hex_5c.Thm_GlobalTheory_FlagCurve_card_crSet_eq_dimGr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ), j ≤ N → (crSet ι N j).card = dimGr ι N j := by
  first | exact @GlobalTheory.FlagCurve.card_crSet_eq_dimGr | exact GlobalTheory.FlagCurve.card_crSet_eq_dimGr | (intros; apply GlobalTheory.FlagCurve.card_crSet_eq_dimGr <;> assumption)
end _root_.GlobalTheory.T

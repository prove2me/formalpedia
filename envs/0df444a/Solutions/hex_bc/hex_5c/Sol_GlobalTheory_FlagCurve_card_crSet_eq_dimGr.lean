-- Prove2me | solution 1 for GlobalTheory.FlagCurve.card_crSet_eq_dimGr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:19:17.176947+00:00
-- url     : https://prove2.me/submissions/36af50df-bfaf-491c-92c0-d24acf0fd2d6

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_38.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDim
import Theorems.hex_f3.hex_28.Thm_GlobalTheory_FlagCurve_card_filter_fin_val_lt
import Theorems.hex_b6.hex_bf.Thm_GlobalTheory_FlagCurve_card_filter_fin_le_val
import Theorems.hex_90.hex_4b.Thm_GlobalTheory_FlagCurve_crSet_eq_product

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurve
namespace GlobalTheory.FlagCurve
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ), j ≤ N →
    (crSet ι N j).card = dimGr ι N j := by
  intro ι _ _ N j h
  rw [crSet_eq_product, Finset.card_product, Finset.card_product, Finset.card_univ,
    card_filter_fin_val_lt N j h, card_filter_fin_le_val N j]
  rfl
end GlobalTheory.FlagCurve

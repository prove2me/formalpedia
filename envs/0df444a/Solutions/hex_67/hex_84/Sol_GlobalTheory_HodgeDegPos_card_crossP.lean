-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.card_crossP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:09.076592+00:00
-- url     : https://prove2.me/submissions/6d5b3b65-bd60-4a38-9214-50573dbd902e

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Theorems.hex_d8.hex_70.Thm_GlobalTheory_HodgeDegPos_card_fin_filter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [DecidableEq ι]
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution (j : ℕ) (hj : j ≤ N) : (crossP ι N j).card = dimGr ι N j := by
  have : crossP ι N j = Finset.univ ×ˢ ((Finset.univ.filter fun i : Fin N => (i : ℕ) < j) ×ˢ
      (Finset.univ.filter fun i : Fin N => j ≤ (i : ℕ))) := by
    ext p; simp [crossP]
  rw [this, Finset.card_product, Finset.card_product, card_fin_filter (fun i => i < j) 0 j hj (by omega),
    card_fin_filter (fun i => j ≤ i) j N le_rfl (by omega)]
  simp [dimGr]
end GlobalTheory.HodgeDegPos

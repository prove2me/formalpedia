-- Prove2me | solution 1 for GlobalTheory.FlagCurve.card_filter_fin_le_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:10:37.534611+00:00
-- url     : https://prove2.me/submissions/c85f3fd3-ce4a-4066-9f82-1403ee30550e

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_38.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDim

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
theorem _root_.solution (N j : ℕ) :
    (Finset.univ.filter fun b : Fin N => j ≤ (b : ℕ)).card = N - j := by
  rw [← Finset.card_map Fin.valEmbedding]
  rw [show (Finset.univ.filter fun b : Fin N => j ≤ (b : ℕ)).map Fin.valEmbedding = Finset.Ico j N by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨ha, a.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩]
  simp
end GlobalTheory.FlagCurve

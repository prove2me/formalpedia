-- Prove2me | solution 1 for GlobalTheory.FlagCurve.crSet_eq_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:10:49.596233+00:00
-- url     : https://prove2.me/submissions/d55a85ef-bd5b-43c1-bbc1-89743001c366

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
theorem _root_.solution (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) :
    crSet ι N j = Finset.univ ×ˢ ((Finset.univ.filter fun a : Fin N => (a : ℕ) < j) ×ˢ
      (Finset.univ.filter fun b : Fin N => j ≤ (b : ℕ))) := by
  ext ⟨τ, a, b⟩
  simp only [crSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨Fin.lt_def.2 (lt_of_lt_of_le h1 h2), h1, h2⟩
end GlobalTheory.FlagCurve

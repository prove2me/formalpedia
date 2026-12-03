-- Prove2me | solution 1 for GlobalTheory.GLq.ResCuspProd.isClass_of_isIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:20:05.059336+00:00
-- url     : https://prove2.me/submissions/bfbdefc2-7f29-4bd3-baac-841b1d618f0a

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_52.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MackeyFormulaHarishChandraRestrictionInductionStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionTwoBlockCuspidalEqZeroStatement
import Definitions.hex_99.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionCuspidalProductSumSubset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.ResCuspProd
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.ResCuspProd
theorem _root_.solution {G : Type} [Group G] {χ : G → ℂ} (h : IsIrr χ) : IsClass χ := by
  obtain ⟨V, _, hV⟩ := h
  intro x y
  rw [← hV, ← hV, FDRep.char_conj]
end GlobalTheory.GLq.ResCuspProd

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModelS.Fhw.Pf_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:59:42.907588+00:00
-- url     : https://prove2.me/submissions/09928d6b-e239-4f95-b537-531544df443b

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_a5.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuOfDifferentiableAt
import Definitions.hex_4b.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionAtOne
import Definitions.hex_02.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKHighestWeight
import Theorems.hex_ad.hex_a5.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_diffAt_prod
import Theorems.hex_36.hex_26.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_lm_diff
import Theorems.hex_45.hex_7b.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_lm_last_ne
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_6c.hex_10.Thm_GlobalTheory_LGrp_HasValueAt_zpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.Fhw
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ModelS.Fhw
theorem _root_.solution {d : Fin n → ℤ} (hd : ∀ j : Fin n, (j : ℕ) + 1 < n → 0 ≤ d j) {g : Mat n} (hg : g ∈ GLs n) :
    DifferentiableAt ℂ (Pf d) g := by
  refine diffAt_prod _ _ fun j _ => (lm_diff j g).zpow ?_
  by_cases hj : (j : ℕ) + 1 < n
  · exact Or.inr (hd j hj)
  · exact Or.inl (lm_last_ne hg j hj)
end GlobalTheory.CompanionTheory.ModelS.Fhw

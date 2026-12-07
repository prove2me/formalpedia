-- Prove2me | solution 1 for GlobalTheory.T.monomial_counts_degree_and_weighted_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:01:26.013483+00:00
-- url     : https://prove2.me/submissions/613dca62-9e1f-4d28-accb-fba5afec5b96

import Mathlib
import Definitions.hex_25.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialCountsDegreeAndWeightedSum
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_fe.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialCountsDegreeAndWeightedSumStatement
import Theorems.hex_de.hex_74.Thm_GlobalTheory_HSShort_monomial_counts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D T : ℕ, 1 ≤ D → D + 1 ≤ T → (∀ a : ℕ, Nat.card (MonoDeg (Fin D) a) = (a + D - 1).choose (D - 1)) ∧ Nat.card (Σ a : Fin (T - D), MonoDeg (Fin D) a) = (T - 1).choose D ∧ (D + 1) * ∑ a ∈ Finset.range (T - D), (a + D - 1).choose (D - 1) * (T - a) = (T - 1).choose D * (T + D * (D + 1)) := by
  first | exact @GlobalTheory.HSShort.monomial_counts | exact GlobalTheory.HSShort.monomial_counts | (intros; apply GlobalTheory.HSShort.monomial_counts <;> assumption)
end _root_.GlobalTheory.T

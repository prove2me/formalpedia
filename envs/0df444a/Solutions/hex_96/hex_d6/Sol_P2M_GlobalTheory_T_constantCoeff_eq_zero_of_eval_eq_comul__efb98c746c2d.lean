-- Prove2me | solution 1 for P2M_GlobalTheory_T_constantCoeff_eq_zero_of_eval_eq_comul__efb98c746c2d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:09:43.204489+00:00
-- url     : https://prove2.me/submissions/bb5b982b-c476-40af-ac36-6de4de00d6e0

import Mathlib
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffEqZeroOfEvalEqComul
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
import Definitions.hex_39.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffEqZeroOfEvalEqComulStatement
import Theorems.hex_0f.hex_0e.Thm_GlobalTheory_constantCoeff_eq_zero_of_eval_eq_comul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (O A : Type) [CommRing O] [CommRing A] [Bialgebra O A] [IsAdicComplete (Ideal.span {(p : O)}) O] {d : ℕ} (x : Fin d → A) (E₂ : MvPowerSeries (Fin d ⊕ Fin d) O →ₐ[O] A ⊗[O] A) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O), (∀ i, Coalgebra.counit (R := O) (x i) = 0) → IsEval p (Sum.elim (fun i => x i ⊗ₜ[O] (1 : A)) fun i => (1 : A) ⊗ₜ[O] x i) E₂ → (∀ i, E₂ (μ i) = Coalgebra.comul (R := O) (x i)) → ∀ i, constantCoeff (μ i) = 0 := by
  first | exact @GlobalTheory.constantCoeff_eq_zero_of_eval_eq_comul | exact GlobalTheory.constantCoeff_eq_zero_of_eval_eq_comul | (intros; apply GlobalTheory.constantCoeff_eq_zero_of_eval_eq_comul <;> assumption)
end _root_.GlobalTheory.T

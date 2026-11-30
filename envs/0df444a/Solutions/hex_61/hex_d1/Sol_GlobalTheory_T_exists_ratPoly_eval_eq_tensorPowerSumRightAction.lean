-- Prove2me | solution 1 for GlobalTheory.T.exists_ratPoly_eval_eq_tensorPowerSumRightAction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:40:40.834808+00:00
-- url     : https://prove2.me/submissions/b6d5e22b-507a-42a6-8ea2-9905afe1c725

import Mathlib
import Definitions.hex_5f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatPolyEvalEqTensorPowerSumRightAction
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_52.hex_26.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatPolyEvalEqTensorPowerSumRightActionStatement
import Theorems.hex_59.hex_37.Thm_GlobalTheory_ClassFin_exists_mvPolynomial_ev_eq_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (d : Fin m → ℕ) (t : TIdx ι d → ℚ), ∃ Φ : TIdx ι d → MvPolynomial (ι × ι) ℚ, ∀ (R : Type) [CommRing R] [Algebra ℚ R] (y : Matrix ι ι R) (k : TIdx ι d), ev (Φ k) y = act d (fun k => algebraMap ℚ R (t k)) y k := by
  first | exact @GlobalTheory.ClassFin.exists_mvPolynomial_ev_eq_act | exact GlobalTheory.ClassFin.exists_mvPolynomial_ev_eq_act | (intros; apply GlobalTheory.ClassFin.exists_mvPolynomial_ev_eq_act <;> assumption)
end _root_.GlobalTheory.T

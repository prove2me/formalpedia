-- Prove2me | solution 1 for GlobalTheory.T.polynomial_det_hermitian_sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:52:32.859305+00:00
-- url     : https://prove2.me/submissions/043180b6-11c9-4f06-afae-6e8680bec059

import Mathlib
import Definitions.hex_07.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDetHermitianSumZero
import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_47.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDetHermitianSumZeroStatement
import Theorems.hex_ca.hex_ee.Thm_GlobalTheory_FibreProj_DetPol_pol_det_perturb_eq_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D d : ℕ) (α β : Type) [Fintype α] [Fintype β], d < Fintype.card β → ∀ (H : α → Matrix (Fin D) (Fin D) ℂ) (P : Matrix (Fin D) (Fin d) ℂ) (Q : Matrix (Fin d) (Fin D) ℂ) (K : β → Matrix (Fin d) (Fin d) ℂ), pol (fun n : α ⊕ β → ℤ => (Matrix.det (∑ a, ((n (Sum.inl a) : ℝ) : ℂ) • H a + ∑ b, ((n (Sum.inr b) : ℝ) : ℂ) • (P * K b * Q))).re) = 0 := by
  first | exact @GlobalTheory.FibreProj.DetPol.pol_det_perturb_eq_zero | exact GlobalTheory.FibreProj.DetPol.pol_det_perturb_eq_zero | (intros; apply GlobalTheory.FibreProj.DetPol.pol_det_perturb_eq_zero <;> assumption)
end _root_.GlobalTheory.T

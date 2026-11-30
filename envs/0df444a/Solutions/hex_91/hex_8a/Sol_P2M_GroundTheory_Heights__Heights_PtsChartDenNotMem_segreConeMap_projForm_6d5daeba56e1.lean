-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_segreConeMap_projForm_6d5daeba56e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:07:54.468592+00:00
-- url     : https://prove2.me/submissions/f44230b8-6e46-4ff9-b183-802431da1020

import Mathlib
import Definitions.hex_3c.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDenNotMem
import Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
import Definitions.hex_56.hex_09.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartA
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_bd.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDenNotMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Algebra ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.PtsChartDenNotMem
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.PtsChartDenNotMem
theorem _root_.solution (J : Ideal (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ)) {e : ℕ}
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (r : Fin (e + 1)) :
    segreConeMap J (projForm Ψ r) = X () * C (Ideal.Quotient.mk J (PtsSegreChart.projPoly Ψ r)) := by
  classical
  simp only [projForm, PtsSegreChart.projPoly, segreConeMap, map_sum, map_mul, aeval_C, aeval_X,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : ∀ c : ℂ, Ideal.Quotient.mk J (C c : MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ) =
      algebraMap ℂ _ c := fun c => rfl
  rw [MvPolynomial.algebraMap_apply, hc]
  ring
end GroundTheory.Heights₂.Heights.PtsChartDenNotMem

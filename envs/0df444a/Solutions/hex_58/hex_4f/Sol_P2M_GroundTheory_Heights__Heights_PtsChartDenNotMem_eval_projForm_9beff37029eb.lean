-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_eval_projForm_9beff37029eb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:09:49.047643+00:00
-- url     : https://prove2.me/submissions/5fe36cc0-0a79-4121-99f7-65390031e163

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
theorem _root_.solution {e : ℕ} (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (r : Fin (e + 1))
    (w : ((k : K) → ι k) → ℂ) : eval w (projForm Ψ r) = Ψ w r := by
  classical
  rw [LinearMap.pi_apply_eq_sum_univ Ψ w]
  simp only [projForm, map_sum, map_mul, eval_C, eval_X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]
end GroundTheory.Heights₂.Heights.PtsChartDenNotMem

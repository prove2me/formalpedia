-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_prod_segrePoly_update_aebb4ff30757
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:14:54.37673+00:00
-- url     : https://prove2.me/submissions/a4592ed5-4827-4cf1-a3c2-f6f23743750b

import Mathlib
import Definitions.hex_3c.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDenNotMem
import Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
import Definitions.hex_56.hex_09.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartA
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_bd.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDenNotMem
import Theorems.hex_44.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_segrePoly_update_1dcd3b7e47c8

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
theorem _root_.solution (a b : (k : K) → ι k) :
    ∏ k, PtsSegreChart.segrePoly (Function.update a k (b k)) =
      PtsSegreChart.segrePoly b * PtsSegreChart.segrePoly a ^ (Fintype.card K - 1) := by
  simp_rw [segrePoly_update, Finset.prod_mul_distrib]
  congr 1
  rw [PtsSegreChart.segrePoly, ← Finset.prod_pow]
  rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun k' => Finset.univ.erase k')
    (fun k k' => by simp [and_comm, eq_comm])]
  refine Finset.prod_congr rfl fun k' _ => ?_
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
end GroundTheory.Heights₂.Heights.PtsChartDenNotMem

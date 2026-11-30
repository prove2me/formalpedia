-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalInfinityConstantChart_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T08:19:58.673776+00:00
-- url     : https://prove2.me/submissions/424f78c1-a325-4115-9fb2-f3b06365f682

import Definitions.hex_3f.hex_5c.Def_QEC_Coding_ExpanderCodes_LPSOriginalLocalMeromorphicOrder
import Definitions.hex_f2.hex_f9.Def_QEC_Coding_AlgebraicGeometry_Places_AnalyticGermEvaluation
import Definitions.hex_32.hex_cc.Def_QEC_Coding_ExpanderCodes_LPSOriginalComplexNormalCharts
import Definitions.hex_b5.hex_31.Def_QEC_Coding_ExpanderCodes_LPSOriginalNormalizationChartEvaluation
import Theorems.hex_f1.hex_89.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerInfinityChartComplexNormalizationAlgEquiv_tmulValue


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open QEC.Coding.AlgebraicGeometry.MeromorphicGerms Filter Topology
noncomputable section
variable (N : ℕ) [NeZero N] (hpos : 0 < N) (hN : 4 ∣ N)
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_bb7e6d852b_18
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_bb7e6d852b_19
local notation "K" => lpsOriginalGeneratedFunctionField N hpos
local notation "J" => FractionRing (Polynomial ℂ)
local notation "P" => Polynomial ℂ
local notation "L" => LPSOriginalCompactMeromorphicGermRing N hN
local notation "IC0" => lpsOriginalComplexNormalZeroChart N hpos
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_bb7e6d852b_26
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_bb7e6d852b_27
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_bb7e6d852b_28
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_bb7e6d852b_30
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_bb7e6d852b_31
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (c : ℂ) :
    (lpsOriginalComplexInfinityConstantRingHom N hpos c).val = algebraMap ℂ K c := by
  rw [lpsOriginalComplexInfinityConstantChartRingHom_apply]
  have h := lpsOriginalIntegerInfinityChartComplexNormalizationAlgEquiv_tmulValue N hpos c 1
  have h1 : (1 : lpsOriginalIntegerNormalInfinityChart N hpos).val = 1 := rfl
  rw [h1, map_one, mul_one] at h
  exact h
end QEC.Coding.TannerLiftedProduct

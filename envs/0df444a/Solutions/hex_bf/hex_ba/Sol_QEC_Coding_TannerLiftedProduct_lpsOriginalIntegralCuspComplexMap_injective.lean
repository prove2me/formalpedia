-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalIntegralCuspComplexMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T02:41:57.258035+00:00
-- url     : https://prove2.me/submissions/7df1164d-6577-4a72-9145-ee9fab55cdde

import Definitions.hex_7d.hex_87.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerAffineModel
import Definitions.hex_7b.hex_64.Def_QEC_Coding_ExpanderCodes_LPSOriginalCosetCuspSeries
import Definitions.hex_10.hex_e3.Def_QEC_Coding_ExpanderCodes_LPSOriginalAnalyticCuspLocalization
import Definitions.hex_5f.hex_70.Def_QEC_Coding_ExpanderCodes_LPSOriginalCoprimeModularReduction
import Theorems.hex_e8.hex_89.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalLevelPhaseRing_complexEmbedding_injective
import Theorems.hex_5b.hex_c3.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalCuspCoefficientMap_injective


set_option autoImplicit false
open Filter Topology
open scoped UpperHalfPlane MatrixGroups
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
attribute [local instance] lpsOriginalLevelPhasePrime_isMaximal
attribute [local instance] lpsOriginalLevelPhaseResidue_field
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (N : ℕ) :
    Function.Injective (lpsOriginalCuspCoefficientMap (lpsOriginalLevelPhaseRing N).val.toRingHom) :=
  lpsOriginalCuspCoefficientMap_injective
    (R := lpsOriginalLevelPhaseRing N) (S := ℂ) (lpsOriginalLevelPhaseRing N).val.toRingHom
    (lpsOriginalLevelPhaseRing_complexEmbedding_injective N)
end QEC.Coding.TannerLiftedProduct

-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.coeff_qExpansion_lpsE2DifferenceModularForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T22:31:57.162925+00:00
-- url     : https://prove2.me/submissions/b83d659e-8fc0-4db1-9665-ddcc1d1e1bdf

import Definitions.hex_97.hex_26.Def_QEC_Coding_ExpanderCodes_LPSQuadraticEisensteinCuspGeneral
import Definitions.hex_ca.hex_4b.Def_QEC_Coding_ExpanderCodes_LPSEisensteinDifference
import Theorems.hex_bc.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsE2Difference_coeff_qExpansion

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped UpperHalfPlane ModularForm MatrixGroups Manifold
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (m : ℕ) (hm : 0 < m) (n : ℕ) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (lpsE2DifferenceModularForm m hm))=
      lpsE2DifferenceCoefficient m n := lpsE2Difference_coeff_qExpansion m hm n
end QEC.Coding.TannerLiftedProduct

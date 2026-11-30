-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsQuaternionFamilyLabel_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T09:57:39.870192+00:00
-- url     : https://prove2.me/submissions/c1cf3d38-256d-42a4-9faa-a06eb74de731

import Definitions.hex_40.hex_24.Def_QEC_Coding_ExpanderCodes_JacobiFourSquareCount
import Definitions.hex_9c.hex_f4.Def_QEC_Coding_ExpanderCodes_TannerGraphExpansion
import Definitions.hex_94.hex_bf.Def_QEC_Coding_ExpanderCodes_LPSFamily
import Theorems.hex_a9.hex_49.Thm_QEC_Coding_TannerLiftedProduct_lpsQuaternionLabel_injective

set_option autoImplicit false
open scoped MatrixGroups
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
variable {p : ℕ}
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :
    Function.Injective (lpsQuaternionFamilyLabel hp hp4 n) :=
  lpsQuaternionLabel_injective (lpsResiduePrimeSequence hp hp4 n)
end QEC.Coding.TannerLiftedProduct

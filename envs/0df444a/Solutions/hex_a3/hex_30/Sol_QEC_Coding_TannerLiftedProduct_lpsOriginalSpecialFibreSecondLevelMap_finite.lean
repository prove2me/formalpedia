-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalSpecialFibreSecondLevelMap_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T09:19:57.212411+00:00
-- url     : https://prove2.me/submissions/800d5be4-b6dc-4a09-b0a0-00468dabf0c6

import Definitions.hex_67.hex_10.Def_QEC_Coding_ExpanderCodes_LPSOriginalSecondIntegerHecke
import Definitions.hex_0a.hex_71.Def_QEC_Coding_ExpanderCodes_LPSOriginalSpecialFibreFrobenius
import Definitions.hex_0d.hex_50.Def_QEC_Coding_ExpanderCodes_LPSOriginalSpecialHecke
import Theorems.hex_df.hex_73.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalSpecialFibreLift_finite
import Theorems.hex_2d.hex_d1.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerNormalGluedSecondLevelMap_finite


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QEC.Coding.AlgebraicGeometry.SchemeFrobenius
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (l N M : ℕ) [Fact l.Prime] [NeZero N] [NeZero M]
    (hNM : N ∣ M) (h4N : 4 ∣ N) (hN : 0 < N) (hM : 0 < M) :
    IsFinite (lpsOriginalSpecialFibreSecondLevelMap l N M hNM h4N hN hM) :=
  lpsOriginalSpecialFibreLift_finite _ _ _ _ _ _ _
    (lpsOriginalIntegerNormalGluedSecondLevelMap_finite N M hNM h4N hN hM)
end QEC.Coding.TannerLiftedProduct

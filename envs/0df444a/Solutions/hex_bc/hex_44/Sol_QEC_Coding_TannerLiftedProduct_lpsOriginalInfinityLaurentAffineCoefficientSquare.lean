-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalInfinityLaurentAffineCoefficientSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T11:38:59.725441+00:00
-- url     : https://prove2.me/submissions/d425f649-9c1e-4160-a289-cdf7e2b0fa30

import Definitions.hex_31.hex_10.Def_QEC_Coding_AlgebraicGeometry_Differentials_AffineChartDescent
import Definitions.hex_21.hex_63.Def_QEC_Coding_ExpanderCodes_LPSOriginalDifferentialImages
import Definitions.hex_c5.hex_61.Def_QEC_Coding_ExpanderCodes_LPSOriginalDifferentialSheaf
import Definitions.hex_47.hex_b4.Def_QEC_Coding_ExpanderCodes_LPSOriginalAffineKaehlerCompatibility
import Definitions.hex_37.hex_c3.Def_QEC_Coding_ExpanderCodes_LPSOriginalNativeGlobalDifferentials

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open CategoryTheory _root_.AlgebraicGeometry Opposite QEC.Coding.AlgebraicGeometry
open scoped _root_.AlgebraicGeometry
noncomputable section
variable (N : ℕ) [NeZero N] (hpos : 0 < N)
local notation "R" => lpsOriginalComplexNormalZeroChart N hpos
local notation "I" => lpsOriginalComplexNormalInfinityChart N hpos
local notation "T" => lpsOriginalComplexNormalLaurentChart N hpos
attribute [local instance] lpsOriginalZeroChartDifferentialAlgebra
  lpsOriginalInfinityChartDifferentialAlgebra lpsOriginalZeroChartDifferentialSMul
  lpsOriginalZeroChartDifferentialModule lpsOriginalZeroChartDifferentialSMulComm
  lpsOriginalZeroChartOmegaSMul lpsOriginalZeroChartOmegaModule
  lpsOriginalInfinityChartDifferentialSMul lpsOriginalInfinityChartDifferentialModule
  lpsOriginalInfinityChartDifferentialSMulComm lpsOriginalInfinityChartOmegaSMul
  lpsOriginalInfinityChartOmegaModule
  LPSOriginalAffineKaehlerCompatibilityDictionary028
  LPSOriginalAffineKaehlerCompatibilityDictionary029
  LPSOriginalAffineKaehlerCompatibilityDictionary030
  LPSOriginalAffineKaehlerCompatibilityDictionary031
  LPSOriginalAffineKaehlerCompatibilityDictionary032
  LPSOriginalAffineKaehlerCompatibilityDictionary033
  LPSOriginalAffineKaehlerCompatibilityDictionary038
  LPSOriginalAffineKaehlerCompatibilityDictionary039
  LPSOriginalAffineKaehlerCompatibilityDictionary040
  LPSOriginalAffineKaehlerCompatibilityDictionary042
  LPSOriginalAffineKaehlerCompatibilityDictionary043
  LPSOriginalAffineKaehlerCompatibilityDictionary044
  LPSOriginalAffineKaehlerCompatibilityDictionary045
  LPSOriginalAffineKaehlerCompatibilityDictionary047
  LPSOriginalAffineKaehlerCompatibilityDictionary048
  LPSOriginalAffineKaehlerCompatibilityDictionary049
  LPSOriginalAffineKaehlerCompatibilityDictionary051
  LPSOriginalAffineKaehlerCompatibilityDictionary052
  LPSOriginalAffineKaehlerCompatibilityDictionary053
  LPSOriginalAffineKaehlerCompatibilityDictionary054
attribute [local instance] QEC.Coding.TannerLiftedProduct.originalZeroLaurentRestrictionOpen
attribute [local instance] QEC.Coding.TannerLiftedProduct.originalInfinityLaurentRestrictionOpen
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution :
    (CommRingCat.ofHom (algebraMap ℂ I) : CommRingCat.of ℂ ⟶ CommRingCat.of I) ≫
      CommRingCat.ofHom (lpsOriginalComplexNormalInfinityToLaurent N hpos) =
        CommRingCat.ofHom (algebraMap ℂ T) := by
  apply CommRingCat.hom_ext
  exact lpsOriginalComplexInfinityConstantOverlapRingHomDiagram N hpos
end QEC.Coding.TannerLiftedProduct

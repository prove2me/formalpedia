-- Prove2me | solution 1 for GlobalTheory.VeryAmpleCharts.isRetrocompact_nonzeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:48:10.735589+00:00
-- url     : https://prove2.me/submissions/ec6a6cfa-50ad-4978-97b0-2559ca60563a

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Theorems.hex_10.hex_e2.Thm_P2M_GlobalTheory_isAffineHom_nonzeroLocus___91e9f6f802dd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.VeryAmpleCharts
variable {Y : Scheme.{0}} {H : LB Y}
namespace GlobalTheory.VeryAmpleCharts
theorem _root_.solution (hH : H.IsLB) (s : LB.Sec H) :
    IsRetrocompact (X := Y) (nonzeroLocus s) := by
  intro V hV hVo
  have := isAffineHom_nonzeroLocus_ι hH s
  have h := (QuasiCompact.isCompact_preimage (f := (nonzeroLocus s).ι) V hVo hV).image
    (nonzeroLocus s).ι.continuous
  rwa [Set.image_preimage_eq_range_inter, Scheme.Opens.range_ι] at h
end GlobalTheory.VeryAmpleCharts

-- Prove2me | solution 1 for GlobalTheory.VeryAmpleCharts.quasiSeparatedSpace_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:41:17.131331+00:00
-- url     : https://prove2.me/submissions/919ed72e-3eff-4647-95de-a5fe163aa285

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Theorems.hex_86.hex_e8.Thm_GlobalTheory_VeryAmpleCharts_isRetrocompact_nonzeroLocus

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
theorem _root_.solution {κ : Type} (hH : H.IsLB) (s : κ → LB.Sec H)
    (hc : ⨆ i, nonzeroLocus (s i) = ⊤) (ha : ∀ i, IsAffineOpen (nonzeroLocus (s i))) :
    QuasiSeparatedSpace Y :=
  QuasiSeparatedSpace.of_isOpenCover (U := fun i => nonzeroLocus (s i)) hc
    (fun i => isRetrocompact_nonzeroLocus hH (s i)) fun i => (ha i).isQuasiSeparated
end GlobalTheory.VeryAmpleCharts

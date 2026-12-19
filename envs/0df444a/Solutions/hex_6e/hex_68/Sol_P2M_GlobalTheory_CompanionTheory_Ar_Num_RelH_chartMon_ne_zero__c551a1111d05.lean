-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_Num_RelH_chartMon_ne_zero__c551a1111d05
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T04:26:27.723004+00:00
-- url     : https://prove2.me/submissions/f68069d3-413b-4ff0-864f-3286929c9b72

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_8a.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleFramesStatement
import Definitions.hex_43.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleChartGenericComparisonStatement
import Definitions.hex_99.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericLinearEquivStatement
import Definitions.hex_78.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeCoordinateGeneratorStatement
import Definitions.hex_89.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleProductStatement
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_93.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticeCharacter
import Theorems.hex_d0.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Num_RelH_coord_ne_zero
import Theorems.hex_a3.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_coord_ne_zero_02026b16ed79
import Theorems.hex_09.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_TraceNormBounds_coord_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.RelH
variable {Ω : Type} [Field Ω] {K : Type} [Fintype K] {ι : K → Type}
namespace GlobalTheory.CompanionTheory.Ar.Num.RelH
theorem _root_.solution {x : (Σ k, ι k) → Ω} {c : ∀ k, ι k} (hc : mseg x c ≠ 0) (b : K → ℤ) :
    chartMon x c b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (coord_ne_zero hc k)
end GlobalTheory.CompanionTheory.Ar.Num.RelH

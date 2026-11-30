-- Prove2me | solution 1 for PositivityTheory.Xgn.A_plucker_frame.prod_zpow_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:48:58.198766+00:00
-- url     : https://prove2.me/submissions/f1c8de48-61e8-4205-b411-cb11d4eab322

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_68.hex_5e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XMinorGraded
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_20.hex_d6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullLine
import Definitions.hex_97.hex_a5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPluckerFrame
import Theorems.hex_80.hex_e0.Thm_PositivityTheory_Xgn_A_plucker_frame_prod_zpow_single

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
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_plucker_frame
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (restrictChart)
open ReciprocityTheory.ChartRestriction.G.Geo (div_mem_chartRing)
namespace PositivityTheory.Xgn.A_plucker_frame
theorem _root_.solution {Ω : Type} [Field Ω] {K : Type} [Fintype K] [DecidableEq K] (z : K → Ω)
    (hz : ∀ k, z k ≠ 0) (p q : K) :
    ∏ k, z k ^ ((Pi.single p 1 : K → ℤ) - Pi.single q 1 : K → ℤ) k = z p / z q := by
  simp only [Pi.sub_apply]
  rw [Finset.prod_congr rfl (fun k _ => zpow_sub₀ (hz k) _ _), Finset.prod_div_distrib,
    prod_zpow_single, prod_zpow_single]
end PositivityTheory.Xgn.A_plucker_frame

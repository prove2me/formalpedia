-- Prove2me | solution 1 for PositivityTheory.Xgn.A_pull_flagpair.aeval_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:53:48.864889+00:00
-- url     : https://prove2.me/submissions/f52eeba1-3586-452e-9ea3-25ef7911ad72

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_96.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalDivisorJoinPullback
import Definitions.hex_1b.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagFrameBaseExtensionStatement
import Definitions.hex_f3.hex_7b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullFlagpair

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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_pull_flagpair
namespace PositivityTheory.Xgn.A_pull_flagpair
theorem _root_.solution {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
    {K K' : Type} {ι : K → Type} {ι' : K' → Type}
    (x : (Σ k, ι k) → Ω) (z : (Σ k, ι' k) → Ω) (f : MRing ι O) :
    aeval (joinCoord x z) (rename (liftVar ι') f) = aeval x f := by
  rw [aeval_rename]
  rfl
end PositivityTheory.Xgn.A_pull_flagpair

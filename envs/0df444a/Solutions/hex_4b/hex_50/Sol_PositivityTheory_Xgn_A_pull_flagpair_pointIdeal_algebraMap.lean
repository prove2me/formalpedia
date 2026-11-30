-- Prove2me | solution 1 for PositivityTheory.Xgn.A_pull_flagpair.pointIdeal_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:39:07.64439+00:00
-- url     : https://prove2.me/submissions/2bf6e00b-1f84-48b0-9198-0961d7e6558e

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_96.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalDivisorJoinPullback
import Definitions.hex_1b.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagFrameBaseExtensionStatement
import Definitions.hex_f3.hex_7b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullFlagpair
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_pull_flagpair
namespace PositivityTheory.Xgn.A_pull_flagpair
theorem _root_.solution {K : Type} {ι : K → Type} (O : Type) [CommRing O] {Ω Ω₁ : Type}
    [Field Ω] [Field Ω₁] [Algebra O Ω] [Algebra O Ω₁] [Algebra Ω Ω₁] [IsScalarTower O Ω Ω₁]
    (x : (Σ k, ι k) → Ω) :
    pointIdeal O (fun p => algebraMap Ω Ω₁ (x p)) = pointIdeal O x := by
  have key : ∀ f : MRing ι O, pointConeMap O (fun p => algebraMap Ω Ω₁ (x p)) f =
      MvPolynomial.map (algebraMap Ω Ω₁) (pointConeMap O x f) := by
    intro f
    simp only [pointConeMap]
    induction f using MvPolynomial.induction_on with
    | C a => simp [IsScalarTower.algebraMap_apply O Ω Ω₁]
    | add p q hp hq => simp [hp, hq]
    | mul_X p v hp => simp [hp]
  ext f
  simp only [pointIdeal, RingHom.mem_ker, key]
  exact map_eq_zero_iff _ (MvPolynomial.map_injective _ (algebraMap Ω Ω₁).injective)
end PositivityTheory.Xgn.A_pull_flagpair

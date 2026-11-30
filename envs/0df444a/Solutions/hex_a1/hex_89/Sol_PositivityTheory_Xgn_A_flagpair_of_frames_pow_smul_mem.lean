-- Prove2me | solution 1 for PositivityTheory.Xgn.A_flagpair_of_frames.pow_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:25:50.866016+00:00
-- url     : https://prove2.me/submissions/f35f6edd-8062-4b29-ae63-4e162209b882

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_dd.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MonomialRatioIntegralModelStatement
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_b8.hex_79.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlagpairOfFrames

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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_flagpair_of_frames
namespace PositivityTheory.Xgn.A_flagpair_of_frames
theorem _root_.solution {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {Ω : Type*} [Field Ω] [Algebra O Ω] {τ : Type*} {y : τ → Ω} {N : ℕ} {V : Type*}
    [AddCommGroup V] [Module Ω V] {ϖ : O} (hϖ : Irreducible ϖ) (E : ChartBundle O y N V) (s : τ)
    (v : V) (c : O) (hc : c ≠ 0) (hv : algebraMap O Ω c • v ∈ E.lat s) :
    ∃ n : ℕ, algebraMap O Ω ϖ ^ n • v ∈ E.lat s := by
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
  refine ⟨n, ?_⟩
  have hmem : algebraMap O Ω (↑u⁻¹ : O) ∈ chartRing O y s := Subalgebra.algebraMap_mem _ _
  have key : algebraMap O Ω ϖ ^ n • v = algebraMap O Ω (↑u⁻¹ : O) • (algebraMap O Ω c • v) := by
    rw [smul_smul, ← map_mul, hu, ← mul_assoc, Units.inv_mul, one_mul, map_pow]
  rw [key]
  exact E.stable s _ hmem _ hv
end PositivityTheory.Xgn.A_flagpair_of_frames

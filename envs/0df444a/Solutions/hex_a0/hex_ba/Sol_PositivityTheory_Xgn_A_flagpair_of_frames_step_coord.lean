-- Prove2me | solution 1 for PositivityTheory.Xgn.A_flagpair_of_frames.step_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:25:53.228985+00:00
-- url     : https://prove2.me/submissions/dc7aeb15-0ab0-4d9a-80dc-4d72aef2c5b7

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_dd.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MonomialRatioIntegralModelStatement
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_b8.hex_79.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlagpairOfFrames
import Theorems.hex_f3.hex_1e.Thm_PositivityTheory_Xgn_A_flagpair_of_frames_repr_expand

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
variable {Ω : Type*} [Field Ω] {V : Type*} [AddCommGroup V] [Module Ω V] {N : ℕ}
namespace PositivityTheory.Xgn.A_flagpair_of_frames
theorem _root_.solution (w w' : Module.Basis (Fin N) Ω V)
    (h : ∀ i j : Fin N, i < j → w.repr (w' i) j = 0) (i : Fin N) (v : V)
    (hv : ∀ j, i < j → w'.repr v j = 0) : w.repr v i = w'.repr v i * w.repr (w' i) i := by
  rw [repr_expand w w' v i, Finset.sum_eq_single i]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with hl | hl
    · rw [h l i hl, mul_zero]
    · rw [hv l hl, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi
end PositivityTheory.Xgn.A_flagpair_of_frames

-- Prove2me | solution 1 for PositivityTheory.Xgn.A_bundle_ops.coord_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:23:30.304251+00:00
-- url     : https://prove2.me/submissions/2774c146-87be-449c-8b9e-12e5312e7fdf

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_76.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumMemLoc
import Definitions.hex_b2.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_df.hex_00.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOps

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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_bundle_ops
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω] {K : Type} [Fintype K]
  {ι : K → Type} (x : (Σ k, ι k) → Ω)
namespace PositivityTheory.Xgn.A_bundle_ops
theorem _root_.solution [DecidableEq K] (s t : ∀ k, ι k) (ht : mseg x t ≠ 0) (k : K) :
    x ⟨k, s k⟩ / x ⟨k, t k⟩ ∈ chartRing O (mseg x) t := by
  have hx : ∀ k, x ⟨k, t k⟩ ≠ 0 := fun k => Finset.prod_ne_zero_iff.1 ht k (Finset.mem_univ k)
  have h := div_mem (O := O) x (fun j => if j = k then s j else t j) t
  have e : mseg x (fun j => if j = k then s j else t j) / mseg x t = x ⟨k, s k⟩ / x ⟨k, t k⟩ := by
    simp only [mseg]
    rw [← Finset.prod_div_distrib, Finset.prod_eq_single k]
    · simp
    · intro j _ hj
      simp [hj, hx j]
    · simp
  rwa [e] at h
end PositivityTheory.Xgn.A_bundle_ops

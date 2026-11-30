-- Prove2me | solution 1 for PositivityTheory.Xgn.A_bundle_ops.locFree_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:23:33.807443+00:00
-- url     : https://prove2.me/submissions/5373f8e3-2606-48e0-8d21-a8feb64c7ebb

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
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {V V₁ : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
namespace PositivityTheory.Xgn.A_bundle_ops
theorem _root_.solution (R : Subalgebra O Ω) {N : ℕ} (L : AddSubgroup V) (e : V₁ ≃ₗ[Ω] V)
    (L₁ : AddSubgroup V₁) (h₁ : ∀ w, w ∈ L₁ ↔ e w ∈ L) (h : LocFree R N L) : LocFree R N L₁ := by
  obtain ⟨hL, k, f, c, hf, hc, h1, hb⟩ := h
  refine ⟨fun r hr w hw => ?_, k, f, c, hf, hc, h1, fun l => ?_⟩
  · rw [h₁, map_smul]
    exact hL r hr _ ((h₁ w).1 hw)
  obtain ⟨b, hli, hsp, hb⟩ := hb l
  refine ⟨e.symm ∘ b, hli.map' e.symm.toLinearMap e.symm.ker, ?_, fun w => ?_⟩
  · have : Set.range (e.symm ∘ b) = e.symm.toLinearMap '' Set.range b := Set.range_comp _ _
    rw [this, ← Submodule.map_span, hsp, Submodule.map_top, LinearEquiv.range]
  · simp only [h₁, map_smul]
    rw [hb]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    rw [← e.symm.injective.eq_iff, e.symm_apply_apply]
    simp only [map_sum, map_smul, Function.comp_apply]
end PositivityTheory.Xgn.A_bundle_ops

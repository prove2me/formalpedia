-- Prove2me | solution 1 for CoverDenseAlt.finsum_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:53:39.832742+00:00
-- url     : https://prove2.me/submissions/4325fd54-41ac-441b-aca5-9c3345f47dd0

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_5a.hex_43.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_LineHtInvariantBaseChangeScaling
import Theorems.hex_1a.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_log_support_finite
import Theorems.hex_d9.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_product_formula
import Theorems.hex_08.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_finsum_log_iSup_algebraMap_ec5718db4e82
import Theorems.hex_ec.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_iSup_place_pos_10fee29093fa
import Theorems.hex_2b.hex_19.Thm_P2M_GroundTheory_Heights__Heights_support_log_iSup_place_finite_eb17bd99c37b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open CoverDenseAlt
namespace CoverDenseAlt
theorem _root_.solution {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    {J : Type} [Fintype J] (x : J → L) (hx : x ≠ 0) (c : L') (hc : c ≠ 0) :
    ∑ᶠ v : FinitePlace L', Real.log (⨆ i, v (c * algebraMap L L' (x i))) =
      -(∑ σ : L' →+* ℂ, Real.log ‖σ c‖) +
        Module.finrank L L' * ∑ᶠ v : FinitePlace L, Real.log (⨆ i, v (x i)) := by
  have hy : (fun i => algebraMap L L' (x i)) ≠ 0 := by
    intro h
    apply hx
    funext i
    exact (map_eq_zero_iff _ (algebraMap L L').injective).1 (congrFun h i)
  have key : ∀ v : FinitePlace L', Real.log (⨆ i, v (c * algebraMap L L' (x i))) =
      Real.log (v c) + Real.log (⨆ i, v (algebraMap L L' (x i))) := by
    intro v
    have hvc : 0 < v c := FinitePlace.pos_iff.2 hc
    have h1 : (⨆ i, v (c * algebraMap L L' (x i))) = v c * ⨆ i, v (algebraMap L L' (x i)) := by
      rw [Real.mul_iSup_of_nonneg hvc.le]
      refine iSup_congr fun i => ?_
      exact map_mul v _ _
    rw [h1, Real.log_mul hvc.ne' (GroundTheory.Heights₂.Heights.iSup_place_pos hy v).ne']
  rw [finsum_congr key, finsum_add_distrib (SecLow.log_support_finite hc)
    (GroundTheory.Heights₂.Heights.support_log_iSup_place_finite hy), SecLow.product_formula c hc,
    GroundTheory.Heights₂.Heights.finsum_log_iSup_algebraMap hx]
end CoverDenseAlt

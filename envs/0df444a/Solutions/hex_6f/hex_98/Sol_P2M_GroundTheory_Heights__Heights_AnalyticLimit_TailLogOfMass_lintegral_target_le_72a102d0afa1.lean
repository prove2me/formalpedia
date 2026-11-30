-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_lintegral_target_le_72a102d0afa1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:01.388133+00:00
-- url     : https://prove2.me/submissions/1229a78a-a97c-4281-a0c0-b17125f88df4

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Theorems.hex_5c.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_locDens_nonneg_on_2ac9d683282f
import Theorems.hex_57.hex_df.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_locDens_chart_on_96402480b6f5
import Theorems.hex_fc.hex_7b.Thm_ReciprocityTheory_AnForm_A_lintegral_image_eq_lintegral_normSq_det_mul
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {Yo : Set X}
  {th : LocPot X} {u : Fin D → X → ℝ}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
theorem _root_.solution (hYo : IsOpen Yo) (hth : IsPotential A th)
    (hu : ∀ i, A.SmoothOn Yo (u i)) (hnn : ∀ i, FormNonneg A Yo (potForm th (u i)))
    (P : ChartPartition A) (h : X → ℝ) (h0 : ∀ x, 0 ≤ h x) (hoff : ∀ x, x ∉ Yo → h x = 0)
    (j : Fin A.n) (hm : AEMeasurable (fun y => h ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y)
      (volume.restrict (A.chart j).target)) :
    ∫⁻ y in (A.chart j).target, ENNReal.ofReal (h ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y) ≤
      ∑ i, ∫⁻ z in (A.chart i).target, ENNReal.ofReal (P.χ i ((A.chart i).symm z) *
        h ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) := by
  have hT : MeasurableSet (A.chart j).target := (A.chart j).open_target.measurableSet
  have hχ : ∀ i, ContinuousOn (fun y => P.χ i ((A.chart j).symm y)) (A.chart j).target := by
    intro i
    have := (P.smooth i j).continuousOn
    rw [Set.preimage_univ, Set.inter_univ] at this
    exact this
  have hsplit : ∀ y ∈ (A.chart j).target,
      ENNReal.ofReal (h ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y) =
        ∑ i, ENNReal.ofReal (P.χ i ((A.chart j).symm y) *
          (h ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y)) := by
    intro y hy
    by_cases hyY : (A.chart j).symm y ∈ Yo
    · have ha : 0 ≤ h ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y :=
        mul_nonneg (h0 _) (locDens_nonneg_on hYo hth hu hnn j hy hyY)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (P.nonneg i _) ha),
        ← Finset.sum_mul, P.sum_eq_one, one_mul]
    · simp [hoff _ hyY]
  rw [setLIntegral_congr_fun hT hsplit, lintegral_finsetSum' (f := fun i y => ENNReal.ofReal
    (P.χ i ((A.chart j).symm y) * (h ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y))) _ (fun i _ =>
    ENNReal.measurable_ofReal.comp_aemeasurable (((hχ i).aemeasurable hT).mul hm))]
  refine Finset.sum_le_sum fun i _ => ?_
  have hU : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart i).source) :=
    (A.chart j).isOpen_inter_preimage_symm (A.chart i).open_source
  have hτ : AnalyticOnNhd ℂ (A.chart i ∘ (A.chart j).symm)
      ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart i).source) := A.holo j i
  have hinj : Set.InjOn (A.chart i ∘ (A.chart j).symm)
      ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart i).source) := by
    intro a ha b hb hab
    exact (A.chart j).symm.injOn ha.1 hb.1 ((A.chart i).injOn ha.2 hb.2 hab)
  have himg : (A.chart i ∘ (A.chart j).symm) ''
      ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart i).source) ⊆ (A.chart i).target := by
    rintro _ ⟨z, hz, rfl⟩; exact (A.chart i).map_source hz.2
  calc ∫⁻ y in (A.chart j).target, ENNReal.ofReal (P.χ i ((A.chart j).symm y) *
          (h ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y))
        = ∫⁻ y in (A.chart j).target,
          ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart i).source).indicator
            (fun y => ENNReal.ofReal (P.χ i ((A.chart j).symm y) *
              (h ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y))) y := by
          refine setLIntegral_congr_fun hT fun y hy => ?_
          by_cases hyU : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart i).source
          · rw [indicator_of_mem hyU]
          · rw [indicator_of_notMem hyU]
            have h1 : (A.chart j).symm y ∉ (A.chart i).source := fun h' => hyU ⟨hy, h'⟩
            have h2 : (A.chart j).symm y ∉ tsupport (P.χ i) := fun h' =>
              h1 (P.tsupport_subset i h')
            simp [image_eq_zero_of_notMem_tsupport h2]
      _ ≤ ∫⁻ y, ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart i).source).indicator
            (fun y => ENNReal.ofReal (P.χ i ((A.chart j).symm y) *
              (h ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y))) y := setLIntegral_le_lintegral _ _
      _ = ∫⁻ y in (A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart i).source,
            ENNReal.ofReal (P.χ i ((A.chart j).symm y) *
              (h ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y)) := lintegral_indicator hU.measurableSet _
      _ = ∫⁻ y in (A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart i).source,
            ENNReal.ofReal (Complex.normSq
              (ReciprocityTheory.AnForm.A.jacC (A.chart i ∘ (A.chart j).symm) y).det) *
            (fun z => ENNReal.ofReal (P.χ i ((A.chart i).symm z) *
              h ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z)) ((A.chart i ∘ (A.chart j).symm) y) := by
          refine setLIntegral_congr_fun hU.measurableSet fun y hy => ?_
          have hs : (A.chart i).symm (A.chart i ((A.chart j).symm y)) = (A.chart j).symm y :=
            (A.chart i).left_inv hy.2
          show ENNReal.ofReal (P.χ i ((A.chart j).symm y) *
              (h ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y)) =
            ENNReal.ofReal (Complex.normSq
              (ReciprocityTheory.AnForm.A.jacC (A.chart i ∘ (A.chart j).symm) y).det) *
            ENNReal.ofReal (P.χ i ((A.chart i).symm (A.chart i ((A.chart j).symm y))) *
              h ((A.chart i).symm (A.chart i ((A.chart j).symm y))) *
              locDens A (fun i => potForm th (u i)) i (A.chart i ((A.chart j).symm y)))
          rw [hs, ← ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
          by_cases hyY : (A.chart j).symm y ∈ Yo
          · rw [locDens_chart_on hYo hth hu j i hy.1 hy.2 hyY]
            congr 1
            ring
          · simp [hoff _ hyY]
      _ = ∫⁻ z in (A.chart i ∘ (A.chart j).symm) ''
            ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart i).source),
            ENNReal.ofReal (P.χ i ((A.chart i).symm z) * h ((A.chart i).symm z) *
              locDens A (fun i => potForm th (u i)) i z) :=
          (ReciprocityTheory.AnForm.A.lintegral_image_eq_lintegral_normSq_det_mul _ _ hU hτ hinj
            (fun z => ENNReal.ofReal (P.χ i ((A.chart i).symm z) * h ((A.chart i).symm z) *
              locDens A (fun i => potForm th (u i)) i z))).symm
      _ ≤ ∫⁻ z in (A.chart i).target, ENNReal.ofReal (P.χ i ((A.chart i).symm z) *
            h ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) := lintegral_mono_set himg
end GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass

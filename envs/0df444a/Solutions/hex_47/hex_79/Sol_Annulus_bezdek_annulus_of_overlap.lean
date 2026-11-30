-- Prove2me | solution 1 for Annulus.bezdek_annulus_of_overlap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:45.994017+00:00
-- url     : https://prove2.me/submissions/29f90525-bf69-439a-83a6-8509320e534c

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Theorems.hex_c7.hex_44.Thm_Annulus_Plank_measurableSet_carrier
public import Theorems.hex_46.hex_8c.Thm_Annulus_measurable_relDensity
public import Theorems.hex_18.hex_ab.Thm_Annulus_relWidthMeasure_plank_le
public import Theorems.hex_d6.hex_91.Thm_Annulus_relWidthMeasure_unitDisk

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {c : ℝ} (hc : 0 < c) (hov : OverlapTheoremWith c) :
    ∃ rStar > 0, ∀ F : Finset Plank,
      unitDisk \ closedBall 0 rStar ⊆ ⋃ P ∈ F, P.carrier → 2 ≤ ∑ P ∈ F, P.width := by
  obtain ⟨rOv, hrOv, hov⟩ := hov
  set rStar := min (rOv / 2) (min (c / 2) (1 / 2)) with hrStar
  have hr0 : 0 < rStar := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hr_lt : rStar < rOv := (min_le_left _ _).trans_lt (by linarith)
  have hr_c : rStar ≤ c / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_half : rStar ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨rStar, hr0, fun F hcover => ?_⟩
  set U := ⋃ P ∈ F, P.carrier with hU
  have hH : hole F ⊆ closedBall 0 rStar := by
    intro x hx
    by_contra h
    exact hx.2 (hcover ⟨hx.1, h⟩)
  have hmeasP : ∀ P : Plank, MeasurableSet P.carrier := Plank.measurableSet_carrier
  have hmeasU : MeasurableSet U := Finset.measurableSet_biUnion _ (fun P _ => hmeasP P)
  have hcount_eq : ∀ x, (count F x : ℝ≥0∞) = ∑ P ∈ F, P.carrier.indicator 1 x := by
    intro x
    classical
    simp only [count, Finset.card_filter, Nat.cast_sum, Set.indicator_apply]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    split_ifs <;> simp
  have hmeas_count : Measurable (fun x => (count F x : ℝ≥0∞)) := by
    simp_rw [hcount_eq]
    exact Finset.measurable_sum _ (fun P _ => measurable_one.indicator (hmeasP P))
  have hmeas_g : Measurable (fun x => (count F x : ℝ≥0∞) - 1) :=
    hmeas_count.sub measurable_const
  -- the overlap theorem
  have hexc : ENNReal.ofReal (c / rStar) * volume (hole F) ≤ excess F :=
    hov F rStar hr0 hr_lt hH
  have h2 : (2 : ℝ) ≤ c / rStar := by rw [le_div_iff₀ hr0]; linarith
  -- `μ(H) ≤ |H| / π`
  have hmuH : relWidthMeasure (hole F) ≤ ENNReal.ofReal (1 / π) * volume (hole F) := by
    rw [relWidthMeasure, withDensity_apply' _ (hole F)]
    calc ∫⁻ x in hole F, relDensity x ≤ ∫⁻ _ in hole F, ENNReal.ofReal (1 / π) := by
          refine setLIntegral_mono measurable_const (fun x hx => ?_)
          have hx' : ‖x‖ ≤ 1 / 2 := by
            have := hH hx
            rw [mem_closedBall, dist_zero_right] at this
            linarith
          have hs : 1 / 2 ≤ √(1 - ‖x‖ ^ 2) := by
            rw [Real.le_sqrt (by norm_num)] <;> nlinarith [norm_nonneg x]
          unfold relDensity
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_div_iff₀ (by positivity) pi_pos]
          nlinarith [pi_pos]
      _ = ENNReal.ofReal (1 / π) * volume (hole F) := setLIntegral_const _ _
  -- `∫ (M - 1) dμ ≥ I(𝒫) / (2π)`
  have hexcμ : ENNReal.ofReal (1 / (2 * π)) * excess F ≤
      ∫⁻ x, ((count F x : ℝ≥0∞) - 1) ∂relWidthMeasure := by
    rw [relWidthMeasure, lintegral_withDensity_eq_lintegral_mul₀
      measurable_relDensity.aemeasurable hmeas_g.aemeasurable, excess,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (setLIntegral_le_lintegral unitDisk _)
    refine lintegral_mono_ae ?_
    have hsph := Measure.addHaar_sphere (volume : Measure Plane) 0 1
    filter_upwards [(ae_restrict_iff' measurableSet_closedBall).2
      (Filter.Eventually.of_forall fun x (hx : x ∈ unitDisk) => hx),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hsph)] with x hxD hxS
    have hx1 : ‖x‖ < 1 := by
      rw [unitDisk, mem_closedBall, dist_zero_right] at hxD
      rw [mem_sphere, dist_zero_right] at hxS
      exact lt_of_le_of_ne hxD hxS
    simp only [Pi.mul_apply]
    gcongr
    unfold relDensity
    apply ENNReal.ofReal_le_ofReal
    have hpos : 0 < √(1 - ‖x‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg x])
    have hle : √(1 - ‖x‖ ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [norm_nonneg x])
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pi_pos]
  have hgH : relWidthMeasure (hole F) ≤
      ∫⁻ x, ((count F x : ℝ≥0∞) - 1) ∂relWidthMeasure := by
    refine hmuH.trans (le_trans ?_ hexcμ)
    calc ENNReal.ofReal (1 / π) * volume (hole F)
        ≤ (ENNReal.ofReal (1 / (2 * π)) * ENNReal.ofReal (c / rStar)) * volume (hole F) := by
          gcongr
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ pi_pos (by positivity)]
          nlinarith [pi_pos]
      _ ≤ ENNReal.ofReal (1 / (2 * π)) * excess F := by
          rw [mul_assoc]; gcongr
  -- pointwise `M ≥ 𝟙_U + (M - 1)`
  have hpt : ∀ x, U.indicator 1 x + ((count F x : ℝ≥0∞) - 1) ≤ (count F x : ℝ≥0∞) := by
    intro x
    by_cases hx : x ∈ U
    · have h1 : (1 : ℝ≥0∞) ≤ count F x := by
        rw [hU, mem_iUnion₂] at hx
        obtain ⟨P, hP, hxP⟩ := hx
        classical
        have : 0 < count F x := Finset.card_pos.2 ⟨P, Finset.mem_filter.2 ⟨hP, hxP⟩⟩
        exact_mod_cast this
      rw [Set.indicator_of_mem hx, Pi.one_apply, add_tsub_cancel_of_le h1]
    · rw [Set.indicator_of_notMem hx, zero_add]
      exact tsub_le_self
  -- `D ⊆ U ∪ H`
  have hDsub : unitDisk ⊆ U ∪ hole F := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · exact Or.inr ⟨hx, hxU⟩
  have hmain : (1 : ℝ≥0∞) ≤ ∑ P ∈ F, ENNReal.ofReal (P.width / 2) := by
    calc (1 : ℝ≥0∞) = relWidthMeasure unitDisk := relWidthMeasure_unitDisk.symm
      _ ≤ relWidthMeasure (U ∪ hole F) := measure_mono hDsub
      _ ≤ relWidthMeasure U + relWidthMeasure (hole F) := measure_union_le _ _
      _ ≤ relWidthMeasure U + ∫⁻ x, ((count F x : ℝ≥0∞) - 1) ∂relWidthMeasure := by
          gcongr
      _ = ∫⁻ x, (U.indicator 1 x + ((count F x : ℝ≥0∞) - 1)) ∂relWidthMeasure := by
          rw [lintegral_add_left (measurable_one.indicator hmeasU), lintegral_indicator_one hmeasU]
      _ ≤ ∫⁻ x, (count F x : ℝ≥0∞) ∂relWidthMeasure := lintegral_mono hpt
      _ = ∑ P ∈ F, relWidthMeasure P.carrier := by
          simp_rw [hcount_eq]
          rw [lintegral_finset_sum _ (fun P _ => measurable_one.indicator (hmeasP P))]
          exact Finset.sum_congr rfl (fun P _ => lintegral_indicator_one (hmeasP P))
      _ ≤ ∑ P ∈ F, ENNReal.ofReal (P.width / 2) :=
          Finset.sum_le_sum (fun P _ => relWidthMeasure_plank_le P)
  have hw : ∀ P : Plank, 0 ≤ P.width / 2 := fun P => by
    have := P.a_le_b; unfold Plank.width; linarith
  rw [← ENNReal.ofReal_sum_of_nonneg (fun P _ => hw P), ENNReal.one_le_ofReal,
    ← Finset.sum_div] at hmain
  linarith
end Annulus

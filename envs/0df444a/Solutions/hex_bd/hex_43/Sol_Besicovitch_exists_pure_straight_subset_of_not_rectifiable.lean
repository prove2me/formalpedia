-- Prove2me | solution 1 for Besicovitch.exists_pure_straight_subset_of_not_rectifiable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:21:03.4683+00:00
-- url     : https://prove2.me/submissions/62ea614c-d72c-4fb6-9fe0-84d28e0b6831

module
public import Definitions.hex_d1.hex_a1.Def_Besicovitch_Measure_DensityLocalization
public import Definitions.hex_c9.hex_cf.Def_Besicovitch_Rectifiability_Decomposition
public import Definitions.hex_f6.hex_15.Def_Besicovitch_Rectifiability_StraightReduction
public import Theorems.hex_b3.hex_72.Thm_Besicovitch_IsCountablyOneRectifiable_mono
public import Theorems.hex_db.hex_de.Thm_Besicovitch_IsCountablyOneRectifiable_union
public import Theorems.hex_6a.hex_d2.Thm_Besicovitch_IsPurelyOneUnrectifiable_mono
public import Theorems.hex_54.hex_ae.Thm_Besicovitch_ae_lt_lowerOneDensity_of_subset_of_straight
public import Theorems.hex_1b.hex_ff.Thm_Besicovitch_exists_rectifiable_pure_decomposition
public import Theorems.hex_9e.hex_ee.Thm_Besicovitch_exists_straight_measure_restrict_subset
public import Theorems.hex_9a.hex_80.Thm_Besicovitch_isCountablyOneRectifiable_of_measure_zero


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [MetricSpace E] [CompleteSpace E] [Nonempty E]
  [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
namespace Besicovitch
theorem _root_.solution
    {e : Set E} (he : MeasurableSet e) (he_fin : μH[1] e < ∞)
    (he_not_rectifiable : ¬IsCountablyOneRectifiable e)
    {beta gamma : ℝ} (hbeta : 0 ≤ beta) (hbeta_gamma : beta < gamma)
    (hdensity : ∀ᵐ x ∂μH[1].restrict e,
      ENNReal.ofReal gamma ≤ lowerOneDensity e x) :
    ∃ a : Set E,
      MeasurableSet a ∧ a ⊆ e ∧ 0 < μH[1] a ∧ μH[1] a < ∞ ∧
        IsPurelyOneUnrectifiable a ∧ IsStraightMeasure (μH[1].restrict a) ∧
          ∀ᵐ x ∂μH[1].restrict a,
            ENNReal.ofReal beta < lowerOneDensity a x := by
  obtain ⟨r, p, hr_measurable, hp_measurable, hr_subset, hp_eq,
      hr_rectifiable, hp_pure⟩ :=
    exists_rectifiable_pure_decomposition he he_fin
  have hp_subset : p ⊆ e := by
    rw [hp_eq]
    exact sdiff_subset
  have hp_fin : μH[1] p < ∞ := (measure_mono hp_subset).trans_lt he_fin
  have hp_pos : 0 < μH[1] p := by
    apply pos_iff_ne_zero.mpr
    intro hp_zero
    have hp_rectifiable : IsCountablyOneRectifiable p :=
      isCountablyOneRectifiable_of_measure_zero hp_zero
    have he_union : e = r ∪ p := by
      rw [hp_eq]
      exact (union_sdiff_cancel hr_subset).symm
    exact he_not_rectifiable (he_union ▸ hr_rectifiable.union hp_rectifiable)
  obtain ⟨a, ha_measurable, ha_subset_p, ha_pos, ha_straight⟩ :=
    exists_straight_measure_restrict_subset hp_measurable hp_pos hp_fin
  have ha_subset_e : a ⊆ e := ha_subset_p.trans hp_subset
  have ha_fin : μH[1] a < ∞ := (measure_mono ha_subset_e).trans_lt he_fin
  have ha_pure : IsPurelyOneUnrectifiable a := hp_pure.mono ha_subset_p
  have hdensity_a : ∀ᵐ x ∂μH[1].restrict a,
      ENNReal.ofReal gamma ≤ lowerOneDensity e x :=
    ae_mono (Measure.restrict_mono ha_subset_e le_rfl) hdensity
  have ha_density := ae_lt_lowerOneDensity_of_subset_of_straight
    ha_measurable ha_subset_e he_fin ha_straight hbeta hbeta_gamma hdensity_a
  exact ⟨a, ha_measurable, ha_subset_e, ha_pos, ha_fin, ha_pure, ha_straight, ha_density⟩
end Besicovitch

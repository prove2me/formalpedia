-- Prove2me | solution 1 for Besicovitch.ae_lt_lowerOneDensity_of_subset_of_straight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:53.739437+00:00
-- url     : https://prove2.me/submissions/d89651f9-f787-4a51-850d-d00eb5a3b1d2

module
public import Definitions.hex_85.hex_22.Def_Besicovitch_Rectifiability_DensityPoint
public import Definitions.hex_f0.hex_19.Def_Besicovitch_Rectifiability_Straight
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
public import Definitions.hex_d1.hex_a1.Def_Besicovitch_Measure_DensityLocalization
public import Theorems.hex_a1.hex_2c.Thm_Besicovitch_le_lowerOneDensity_of_eventually_ball_measure_ge
public import Theorems.hex_c4.hex_9f.Thm_Besicovitch_IsStraightMeasure_ae_exists_scale_measure_closedBall_lt
public import Theorems.hex_fc.hex_3d.Thm_Besicovitch_lowerOneDensity_eventually_ball_measure_gt
public import Theorems.hex_f8.hex_6d.Thm_Besicovitch_mem_badConvexSets
attribute [local simp] Besicovitch.mem_badConvexSets



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
namespace Besicovitch
theorem _root_.solution
    {e a : Set E} (ha : MeasurableSet a) (hae : a ⊆ e)
    (he_fin : μH[1] e < ∞) (ha_straight : IsStraightMeasure (μH[1].restrict a))
    {beta gamma : ℝ} (hbeta : 0 ≤ beta) (hbeta_gamma : beta < gamma)
    (hdensity : ∀ᵐ x ∂μH[1].restrict a,
      ENNReal.ofReal gamma ≤ lowerOneDensity e x) :
    ∀ᵐ x ∂μH[1].restrict a,
      ENNReal.ofReal beta < lowerOneDensity a x := by
  let mu : Measure E := μH[1].restrict a
  let nu : Measure E := μH[1].restrict (e \ a)
  have hmu_fin : mu Set.univ < ∞ := by
    simpa only [mu, Measure.restrict_apply_univ] using
      (measure_mono hae).trans_lt he_fin
  have hnu_fin : nu Set.univ < ∞ := by
    simpa only [nu, Measure.restrict_apply_univ] using
      (measure_mono sdiff_subset).trans_lt he_fin
  letI : IsFiniteMeasure mu := ⟨hmu_fin⟩
  letI : IsFiniteMeasure nu := ⟨hnu_fin⟩
  have hsingular : nu ⟂ₘ mu := by
    refine Measure.MutuallySingular.mk (s := a) (t := aᶜ) ?_ ?_ (by simp)
    · simp [nu, Measure.restrict_apply ha]
    · simp [mu, Measure.restrict_apply ha.compl]
  let theta := (beta + gamma) / 2
  let eta := (beta + theta) / 2
  let epsilon := theta - eta
  have hbeta_theta : beta < theta := by
    dsimp only [theta]
    linarith
  have htheta_gamma : theta < gamma := by
    dsimp only [theta]
    linarith
  have hbeta_eta : beta < eta := by
    dsimp only [eta]
    linarith
  have heta_theta : eta < theta := by
    dsimp only [eta]
    linarith
  have htheta_nonneg : 0 ≤ theta := hbeta.trans hbeta_theta.le
  have heta_nonneg : 0 ≤ eta := hbeta.trans hbeta_eta.le
  have hepsilon_pos : 0 < epsilon := by
    dsimp only [epsilon]
    linarith
  have hsmall := ha_straight.ae_exists_scale_measure_closedBall_lt
    hsingular (mul_pos (by norm_num : (0 : ℝ) < 2) hepsilon_pos)
  change ∀ᵐ x ∂mu, ENNReal.ofReal beta < lowerOneDensity a x
  have hdensity_mu : ∀ᵐ x ∂mu,
      ENNReal.ofReal gamma ≤ lowerOneDensity e x := hdensity
  filter_upwards [hsmall, hdensity_mu] with x hxsmall hxe
  have htheta_density : ENNReal.ofReal theta < lowerOneDensity e x :=
    ((ENNReal.ofReal_lt_ofReal_iff (hbeta.trans_lt hbeta_gamma)).2 htheta_gamma).trans_le hxe
  obtain ⟨densityScale, hdensityScale, hmass_e⟩ :=
    lowerOneDensity_eventually_ball_measure_gt htheta_nonneg htheta_density
  obtain ⟨ratioScale, hratioScale, hsmall_on⟩ := hxsmall
  have hmass_a : ∀ r : ℝ, 0 < r → r < min densityScale ratioScale →
      ENNReal.ofReal (2 * eta * r) < μH[1] (a ∩ Metric.ball x r) := by
    intro r hr hrscale
    have hr_density : r < densityScale := hrscale.trans_le (min_le_left _ _)
    have hr_ratio : r < ratioScale := hrscale.trans_le (min_le_right _ _)
    have hnu_le : nu (Metric.closedBall x r) ≤ ENNReal.ofReal (2 * epsilon * r) :=
      (hsmall_on r hr hr_ratio).le
    have he_subset : e ∩ Metric.ball x r ⊆
        (a ∩ Metric.ball x r) ∪ ((e \ a) ∩ Metric.closedBall x r) := by
      intro y hy
      by_cases hya : y ∈ a
      · exact Or.inl ⟨hya, hy.2⟩
      · exact Or.inr ⟨⟨hy.1, hya⟩, Metric.ball_subset_closedBall hy.2⟩
    have he_measure : μH[1] (e ∩ Metric.ball x r) ≤
        μH[1] (a ∩ Metric.ball x r) + nu (Metric.closedBall x r) := by
      calc
        μH[1] (e ∩ Metric.ball x r) ≤
            μH[1] ((a ∩ Metric.ball x r) ∪
              ((e \ a) ∩ Metric.closedBall x r)) := measure_mono he_subset
        _ ≤ μH[1] (a ∩ Metric.ball x r) +
            μH[1] ((e \ a) ∩ Metric.closedBall x r) := measure_union_le _ _
        _ = μH[1] (a ∩ Metric.ball x r) + nu (Metric.closedBall x r) := by
          change μH[1] (a ∩ Metric.ball x r) +
              μH[1] ((e \ a) ∩ Metric.closedBall x r) =
            μH[1] (a ∩ Metric.ball x r) +
              (μH[1].restrict (e \ a)) (Metric.closedBall x r)
          rw [Measure.restrict_apply measurableSet_closedBall]
          congr 1
          exact congrArg μH[1] (inter_comm _ _)
    by_contra hnot
    have ha_upper : μH[1] (a ∩ Metric.ball x r) ≤
        ENNReal.ofReal (2 * eta * r) := le_of_not_gt hnot
    have he_upper : μH[1] (e ∩ Metric.ball x r) ≤
        ENNReal.ofReal (2 * theta * r) := by
      calc
        μH[1] (e ∩ Metric.ball x r) ≤
            μH[1] (a ∩ Metric.ball x r) + nu (Metric.closedBall x r) := he_measure
        _ ≤ ENNReal.ofReal (2 * eta * r) + ENNReal.ofReal (2 * epsilon * r) :=
          add_le_add ha_upper hnu_le
        _ = ENNReal.ofReal (2 * theta * r) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          dsimp only [epsilon]
          ring
    exact (not_le_of_gt (hmass_e r hr hr_density)) he_upper
  have hscale : 0 < min densityScale ratioScale := lt_min hdensityScale hratioScale
  exact ((ENNReal.ofReal_lt_ofReal_iff (hbeta.trans_lt hbeta_eta)).2 hbeta_eta).trans_le
    (le_lowerOneDensity_of_eventually_ball_measure_ge heta_nonneg hscale fun r hr hrs ↦
      (hmass_a r hr hrs).le)
end Besicovitch

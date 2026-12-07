-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.locally_bounded_right_continuous_martingale_in_right_filtration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:24:07.331094+00:00
-- url     : https://prove2.me/submissions/7d9b840b-5e1c-4f79-9f72-33e9b7411ad7

import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hR : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (hEnv : ∀ T : ℝ≥0, ∃ U : Ω → ℝ, Integrable U P ∧
      ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ T → ‖M t w‖ ≤ U w) :
    Martingale M F.rightCont P := by
  let G := F.rightCont
  have ha : StronglyAdapted G M := fun t =>
    (hM.stronglyAdapted t).mono (F.le_rightCont t)
  refine ⟨ha, ?_⟩
  intro s t hst
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (G.le s) (hM.integrable t)
    (fun _ _ _ => (hM.integrable s).integrableOn) ?_ (ha s).aestronglyMeasurable
  intro A hA _
  rcases hst.eq_or_lt with rfl | hlt
  · rfl
  · let Q := P.restrict A
    have hG (v : ℝ≥0) (hv : s < v) : MeasurableSet[F v] A := by
      have h' : (𝓝[>] s).NeBot := nhdsGT_neBot_of_exists_gt ⟨t,hlt⟩
      have hm : G s ≤ F v := by
        change F.rightCont s ≤ F v
        rw [F.rightCont_eq_of_neBot_nhdsGT s]
        exact iInf₂_le_of_le v hv le_rfl
      exact hm A hA
    have hEq : ∀ᶠ v in 𝓝[>] s, (∫ w, M v w ∂Q) = ∫ w, M t w ∂Q := by
      have hr : ∀ᶠ v : ℝ≥0 in 𝓝[>] s, v < t :=
        nhdsWithin_le_nhds (Iio_mem_nhds hlt)
      filter_upwards [self_mem_nhdsWithin (a := s) (s := Ioi s), hr] with v hsv hvt
      exact hM.setIntegral_eq hvt.le (hG v hsv)
    obtain ⟨U, hU, hB⟩ := hEnv t
    have hPt : ∀ᵐ w ∂Q, Tendsto (fun v => M v w) (𝓝[>] s) (𝓝 (M s w)) := by
      filter_upwards [ae_restrict_of_ae hR (s := A)] with w hw
      exact (hw s).mono Ioi_subset_Ici_self
    have hBound : ∀ᶠ v in 𝓝[>] s, ∀ᵐ w ∂Q, ‖M v w‖ ≤ U w := by
      have hr : ∀ᶠ v : ℝ≥0 in 𝓝[>] s, v < t :=
        nhdsWithin_le_nhds (Iio_mem_nhds hlt)
      filter_upwards [hr] with v hv
      filter_upwards [ae_restrict_of_ae hB (s := A)] with w hw using hw v hv.le
    have hLim := tendsto_integral_filter_of_dominated_convergence (μ := Q) U
      (Eventually.of_forall fun v => (hM.integrable v).aestronglyMeasurable.restrict)
      hBound hU.integrableOn hPt
    have hR' : (𝓝[>] s).NeBot := nhdsGT_neBot_of_exists_gt ⟨t,hlt⟩
    have hConst : Tendsto (fun v : ℝ≥0 => ∫ w, M v w ∂Q) (𝓝[>] s)
        (𝓝 (∫ w, M t w ∂Q)) :=
      tendsto_const_nhds.congr' (hEq.mono (fun _ hv => hv.symm))
    exact tendsto_nhds_unique hLim hConst

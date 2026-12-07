-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_interior_positive_at_reciprocal_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T19:21:12.808369+00:00
-- url     : https://prove2.me/submissions/428f76fc-a9cb-4600-b30d-6b35af129299

import Theorems.hex_e5.hex_2d.Thm_Kyprianou_Ch10_LampertiRepair_strict_interior_positive_from_immediate_shifted_entry
import Theorems.hex_0f.hex_ff.Thm_Kyprianou_Ch10_Bridges_strict_negative_entry_decomposes_after_clean_past
import Theorems.hex_57.hex_c7.Thm_Kyprianou_Ch10_LampertiRepair_reflected_shift_remains_right_continuous
import Theorems.hex_65.hex_97.Thm_Kyprianou_Ch10_LampertiRepair_original_finite_reciprocal_future_factor
import Theorems.hex_bf.hex_16.Thm_Kyprianou_Ch10_LampertiRepair_actual_finite_stopped_state_measurable
import Theorems.hex_69.hex_60.Thm_Kyprianou_Ch10_Bridges_levy_clamped_clock_evaluation_measurable
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Theorems.hex_d1.hex_b8.Thm_Kyprianou_Ch10_LampertiRepair_strict_negative_is_stopping_in_original_right_history
import Theorems.hex_b6.hex_04.Thm_Kyprianou_Ch10_LampertiRepair_original_reciprocal_inverse_is_stopping_time
import Theorems.hex_ff.hex_f8.Thm_Kyprianou_Ch10_LampertiRepair_strict_negative_clock_on_observed_paths
import Theorems.hex_ee.hex_28.Thm_Kyprianou_Ch10_LampertiRepair_raw_strict_negative_passage_from_encoded_rational_observer
import Theorems.hex_5e.hex_c2.Thm_Kyprianou_Ch10_LampertiRepair_actual_driver_strict_negative_regularity
import Theorems.hex_bf.hex_ab.Thm_Kyprianou_Ch10_LampertiRepair_original_driver_raw_laplace_from_independent_killing
import Theorems.hex_dd.hex_c1.Thm_Kyprianou_Ch10_LampertiRepair_centred_original_raw_driver_is_avram_model
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open AvramDividend.Classical
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (F : Filtration Time m) (hF : ∀ t, F t = levyNaturalPast X t)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (x : ℝ) (hx : 0 < x) (hE : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (u : Mass) :
    let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
    ∀ᵐ w ∂X.law x, θ w < Levy.firstStrictNegative X.path w → 0 < X.path (θ w).toNNReal w := by
  let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
  let P := X.law x
  let f (t : Time) (w : Ω) := X.path t w - X.path 0 w
  let Z := fun w t => X.path 0 w - X.path t w
  let Q := P.map Z
  letI : IsProbabilityMeasure P := X.probability x
  have hf (t : Time) : Measurable (f t) := (X.coordinate_measurable t).sub (X.coordinate_measurable 0)
  have hfr (w : Ω) (t : Time) : ContinuousWithinAt (fun r => f r w) (Ici t) t :=
    (hX.1 w t).sub tendsto_const_nhds
  by_cases hMon : ∀ᵐ w ∂P, Monotone (fun t => f t w)
  · have hInit : ∀ᵐ w ∂P, X.path 0 w = x :=
      (mem_ae_iff_prob_eq_one (measurableSet_eq_fun (X.coordinate_measurable 0) measurable_const)).2 (X.initial x)
    filter_upwards [hMon,hInit] with w hw h0 _
    have hZ := hw (zero_le (α := Time) (a := (θ w).toNNReal))
    change X.path 0 w - X.path 0 w ≤ X.path (θ w).toNNReal w - X.path 0 w at hZ
    linarith
  obtain ⟨G,L,_,hLX,_⟩ := Kyprianou.Ch10.LampertiRepair.centred_original_raw_driver_is_avram_model X T hX x (Kyprianou.Ch10.LampertiRepair.original_driver_raw_laplace_from_independent_killing X kill T x hM hI hE hK)
  have he (t : Time) (w : Ω) : L.X t w = -f t w := by simp [hLX,f,neg_sub]
  have hRef : ∀ᵐ w ∂P, Levy.firstStrictNegative f w = 0 :=
    Kyprianou.Ch10.LampertiRepair.actual_driver_strict_negative_regularity P G L f he (Kyprianou.Ch10.LampertiRepair.raw_strict_negative_passage_from_encoded_rational_observer f hf hfr) hMon
  obtain ⟨c,hc,hC⟩ := Kyprianou.Ch10.LampertiRepair.strict_negative_clock_on_observed_paths
  have hZ : Measurable Z := measurable_pi_lambda _ fun t =>
    (X.coordinate_measurable 0).sub (X.coordinate_measurable t)
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have hoc : MeasurableSet {p : Time → ℝ | c (fun t => -(p t)) = 0} :=
    (measurableSet_singleton (0 : Mass)).preimage
      (hc.comp (measurable_pi_lambda _ fun t => (measurable_pi_apply t).neg))
  have hGood : ∀ᵐ p ∂Q, c (fun t => -(p t)) = 0 := by
    apply (ae_map_iff hZ.aemeasurable hoc).2
    filter_upwards [hRef] with w hw
    have hh : (fun t => -(Z w t)) = fun t => f t w := by funext t; simp [Z,f,neg_sub]
    rw [hh,hC _ (hfr w)]
    exact hw
  have hθ : IsStoppingTime F.rightCont θ := Kyprianou.Ch10.LampertiRepair.original_reciprocal_inverse_is_stopping_time X hX u F (fun r => (hF r).ge)
  have hNeg : IsStoppingTime F.rightCont (Levy.firstStrictNegative X.path) :=
    Kyprianou.Ch10.LampertiRepair.strict_negative_is_stopping_in_original_right_history X hX F (fun r t h => by rw [hF]; exact (Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).2.2 r t h)
  let v := fun w => if θ w = ⊤ then 0 else X.path (θ w).toNNReal w
  have hCap (r : Time) : Measurable[F.rightCont r] (fun w => X.path (min (θ w) (r : Mass)).toNNReal w) :=
    (Kyprianou.Ch10.Bridges.levy_clamped_clock_evaluation_measurable X hX u r).mono ((hF r).ge.trans ((F.le_rightCont) r)) le_rfl
  have hv : Measurable[hθ.measurableSpace] v :=
    measurable_snd.comp (Kyprianou.Ch10.LampertiRepair.actual_finite_stopped_state_measurable θ hθ X.path 0 hCap)
  let A := {w | θ w < Levy.firstStrictNegative X.path w ∧ X.path (θ w).toNNReal w = 0}
  have hBefore : MeasurableSet[hθ.measurableSpace] {w | θ w < Levy.firstStrictNegative X.path w} := by
    have heq : {w | θ w < Levy.firstStrictNegative X.path w} =
        {w | Levy.firstStrictNegative X.path w ≤ θ w}ᶜ := by
      ext w
      change θ w < Levy.firstStrictNegative X.path w ↔ ¬ Levy.firstStrictNegative X.path w ≤ θ w
      exact not_le.symm
    rw [heq]
    exact (hNeg.measurableSet_stopping_time_le hθ).compl
  have hA : MeasurableSet[hθ.measurableSpace] A := by
    have He : A = {w | θ w < Levy.firstStrictNegative X.path w} ∩ {w | v w = 0} := by
      ext w
      constructor <;> rintro ⟨h,h'⟩
      · change θ w < Levy.firstStrictNegative X.path w at h
        have hn : θ w ≠ ⊤ := ne_top_of_lt h
        exact ⟨h,by change v w = 0; simpa [v,hn] using h'⟩
      · change θ w < Levy.firstStrictNegative X.path w at h
        have hn : θ w ≠ ⊤ := ne_top_of_lt h
        change v w = 0 at h'
        exact ⟨h,by simpa [v,hn] using h'⟩
    rw [He]
    exact hBefore.inter (hv (measurableSet_singleton _))
  have hHist (r j : Time) (hj : r < j) : MeasurableSet[levyNaturalPast X j]
      (A ∩ {w | θ w ≤ (r : Mass)}) := by
    have HJ : F.rightCont r ≤ levyNaturalPast X j := by
      rw [← hF, F.rightCont_eq]
      exact iInf₂_le j hj
    exact HJ _ (((hθ.measurableSet A).mp hA).2 r)
  have hFut := Kyprianou.Ch10.LampertiRepair.original_finite_reciprocal_future_factor X T kill x u A hX hM hI hE hK
    (hθ.measurableSpace_le _ hA) hHist
  have hAeq : A ∩ {w | θ w ≠ ⊤} = A :=
    inter_eq_left.mpr (fun _ hw => ne_top_of_lt hw.1)
  let V := fun w t => X.path (θ w).toNNReal w - X.path ((θ w).toNNReal+t) w
  have hFact (U : Set (Time → ℝ)) (hU : MeasurableSet U) :
      P (A ∩ V ⁻¹' U) = P A * Q U := by
    have H := hFut U hU
    change P ((A ∩ {w | θ w ≠ ⊤}) ∩ V ⁻¹' U) = P (A ∩ {w | θ w ≠ ⊤}) * Q U at H
    rwa [hAeq] at H
  have hRight (w : Ω) (a r : Time) : ContinuousWithinAt (fun t => X.path (a+t) w) (Ici r) r := by
    have H := Kyprianou.Ch10.LampertiRepair.reflected_shift_remains_right_continuous (fun t => X.path t w) (fun t => hX.1 w t) a r
    have ht : Tendsto (fun t => X.path a w - X.path (a+t) w) (𝓝[≥] r)
        (𝓝 (X.path a w - X.path (a+r) w)) := H
    change Tendsto (fun t => X.path (a+t) w) (𝓝[≥] r) (𝓝 (X.path (a+r) w))
    simpa only [sub_sub_cancel] using tendsto_const_nhds (x := X.path a w) |>.sub ht
  exact Kyprianou.Ch10.LampertiRepair.strict_interior_positive_from_immediate_shifted_entry X.path P Q θ c hc hC hRight (Kyprianou.Ch10.Bridges.strict_negative_entry_decomposes_after_clean_past X.path) hGood hFact

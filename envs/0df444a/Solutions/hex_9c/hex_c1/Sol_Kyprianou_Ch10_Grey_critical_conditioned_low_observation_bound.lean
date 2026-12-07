-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.critical_conditioned_low_observation_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:14:58.848676+00:00
-- url     : https://prove2.me/submissions/84e9ce35-1dcf-4ee0-a75d-b208814b06ed

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_83.hex_33.Thm_Kyprianou_Ch10_Grey_first_observation_two_measure_bound
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_26.hex_c7.Thm_Kyprianou_Ch10_Grey_zero_initial_population_has_zero_coordinates

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)

theorem solution {Ω ι : Type} [m : MeasurableSpace Ω] [LinearOrder ι] [Countable ι]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hT : HasIdentifiedMechanism Y T)
    (x b r : Time) (hr : 0 < r) (hx : 0 < x)
    (C : Conditioning.CandidateLaw Ω) (hC : IsPopulationConditioning Y 0 x C)
    (s : ι → Time) (hs : Monotone s) (hR : ∀ i, r ≤ s i) :
    C.tilted (⋃ i, {w | Y.process (s i) w ≤ (b : Mass)}) ≤
      ((b : Mass) / (x : Mass)) * Y.law x {w | Y.process r w ≠ 0} := by
  let P := Y.law x
  let D := {w | Y.process r w ≠ 0}
  let A : ι → Set Ω := fun i => {w | Y.process (s i) w ≤ (b : Mass)}
  let K := (b : Mass) / (x : Mass)
  obtain ⟨hmono,hpast,hcoord⟩ := population_natural_past Y
  have hDm : MeasurableSet D := (measurableSet_eq_fun (Y.measurable_coordinate r) measurable_const).compl
  have hAbs (u : Time) (hu : r ≤ u) :
      ∀ᵐ w ∂P, Y.process r w = 0 → Y.process u w = 0 := by
    let E := {w | Y.process r w = 0}
    have hE : MeasurableSet[naturalPast Y r] E :=
      hcoord r r le_rfl (measurableSet_singleton 0)
    have he := hM r (u-r) x E {0}ᶜ hE (measurableSet_singleton _).compl
    rw [add_tsub_cancel_of_le hu] at he
    have h0 : extendedTransition Y (u-r) 0 {0}ᶜ = 0 := by
      rw [show (0 : Mass) = ((0 : Time) : Mass) by simp, extendedTransition_finite]
      change ((Y.law 0).map (Y.process (u-r))) ({(0 : Mass)}ᶜ) = 0
      rw [Measure.map_apply (Y.measurable_coordinate _) (measurableSet_singleton (0 : Mass)).compl]
      exact (ae_iff.mp (zero_initial_population_has_zero_coordinates Y T hT (u-r)))
    have hZ : (∫⁻ w in E, extendedTransition Y (u-r) (Y.process r w) {0}ᶜ ∂P) = 0 := by
      refine Eq.trans (lintegral_congr_ae (g := fun _ => (0 : Mass)) ?_) lintegral_zero
      filter_upwards [ae_restrict_mem (hpast r E hE)] with w hw
      change Y.process r w = 0 at hw
      rw [hw,h0]
    rw [ae_iff]
    convert he.trans hZ using 2
    ext w
    simp [E,Classical.not_imp]
  have hThen (i : ι) (B : Set Ω) (hB : MeasurableSet[naturalPast Y (s i)] B)
      (hsub : B ⊆ A i) : C.tilted B ≤ K * (P.restrict D) B := by
    have hBm := hpast (s i) B hB
    rw [hC.2.2 (s i) B (hr.trans_le (hR i)) (hC.2.1 (s i) ▸ hB),Measure.restrict_apply hBm]
    calc
      _ ≤ ∫⁻ w in B, D.indicator (fun _ => K) w ∂P := by
        apply lintegral_mono_ae
        have HH : ∀ᵐ w ∂P.restrict B, Y.process r w = 0 → Y.process (s i) w = 0 :=
          ae_restrict_of_ae (hAbs _ (hR i))
        filter_upwards [HH,ae_restrict_mem hBm] with w hw hwb
        by_cases hd : w ∈ D
        · rw [indicator_of_mem hd]
          have hz : Y.process (s i) w ≤ (b : Mass) := hsub hwb
          have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
          have hZR : (Y.process (s i) w).toReal ≤ (b : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top hz
          dsimp [K]
          rw [← ENNReal.coe_div,← ENNReal.ofReal_coe_nnreal, NNReal.coe_div] <;> try exact hx.ne'
          simpa [populationDensity] using ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hZR hxR.le)
        · rw [indicator_of_notMem hd]
          have h0 : Y.process r w = 0 := by simpa [D] using hd
          simp [populationDensity,hw h0]
      _ = K * P (B ∩ D) := by
        rw [lintegral_indicator hDm,Measure.restrict_restrict hDm,lintegral_const,Measure.restrict_apply_univ,
          inter_comm]
  exact (first_observation_two_measure_bound (P.restrict D) C.tilted
    (fun i => naturalPast Y (s i)) (hmono.comp hs) (fun i => hpast (s i)) A
    (fun i => measurableSet_le (hcoord (s i) (s i) le_rfl) measurable_const) K hThen).trans
      (mul_le_mul' le_rfl (by
        rw [Measure.restrict_apply (MeasurableSet.iUnion fun i =>
          measurableSet_le (Y.measurable_coordinate _) measurable_const)]
        exact measure_mono inter_subset_right))

-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.levy_conditioned_occupation_from_killed_density
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:47:32.998388+00:00
-- url     : https://prove2.me/submissions/90f1b7c3-4025-4179-98a5-9b5a7f22c2dc

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_45.hex_05.Thm_Kyprianou_Ch10_Bridges_levy_conditioned_test_integral
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
import Theorems.hex_e9.hex_6b.Thm_Kyprianou_Ch10_Bridges_positive_conditioning_potential_transfer
import Theorems.hex_ca.hex_d1.Thm_Kyprianou_Ch10_Exercise102Repair_doob_potential_density
import Theorems.hex_b1.hex_cf.Thm_Kyprianou_Ch10_Exercise102Repair_time_conditioned_occupation_of_history_density
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch08 (positiveTimeLebesgue)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X)
    (hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2))
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (hC : IsLevyConditioning X x C) [SFinite C.tilted]
    (d : ℝ → ℝ) (hd : Measurable d)
    (hk : ∀ A : Set ℝ, MeasurableSet A →
        (∫⁻ t : Time, (X.law (x : ℝ)) {w | (t : Mass) < Levy.firstStrictNegative X.path w ∧
          X.path t w ∈ A} ∂positiveTimeLebesgue) =
        ∫⁻ y in A ∩ Ici (0 : ℝ), ENNReal.ofReal (d y))
    (B : Set ℝ) (hB : MeasurableSet B) :
    (∫⁻ t in Ici (0 : ℝ), C.tilted {w | X.path (Real.toNNReal t) w ∈ B}) =
        ∫⁻ y in B ∩ Ici (0 : ℝ), ENNReal.ofReal ((y / (x : ℝ))*d y) := by
  let P := X.law (x : ℝ)
  letI : IsProbabilityMeasure P := X.probability (x : ℝ)
  let D : Set (Time × Ω) := {p | (p.1 : Mass) < Levy.firstStrictNegative X.path p.2}
  let v : Time × Ω → ℝ := fun p => X.path p.1 p.2
  let f : ℝ → Mass := B.indicator (fun y : ℝ => ENNReal.ofReal (y/(x : ℝ)))
  letI : SFinite positiveTimeLebesgue := by
    unfold positiveTimeLebesgue
    infer_instance
  let ν := (volume.restrict (Ici (0 : ℝ))).withDensity (fun y => ENNReal.ofReal (d y))
  have hmτ := Kyprianou.Ch10.Bridges.actualFirstStrictNegativeMeasurable X hX
  have hmD : MeasurableSet D :=
    measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst) (hmτ.comp measurable_snd)
  have hD (t : Time) : MeasurableSet {w | (t,w) ∈ D} :=
    (measurable_const.prodMk measurable_id) hmD
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp (measurable_id.div_const (x : ℝ))).indicator hB
  have hν (A : Set ℝ) (hA : MeasurableSet A) :
      (∫⁻ t, (P.restrict {w | (t,w) ∈ D}) ((v ∘ (fun w => (t,w))) ⁻¹' A) ∂positiveTimeLebesgue) =
      ν A := by
    rw [show ν A = ∫⁻ y in A ∩ Ici (0 : ℝ), ENNReal.ofReal (d y) by
      rw [show ν = _ from rfl, withDensity_apply _ hA, Measure.restrict_restrict hA], ← hk A hA]
    apply lintegral_congr
    intro t
    change (P.restrict {w | (t,w) ∈ D}) (X.path t ⁻¹' A) = _
    rw [Measure.restrict_apply (X.coordinate_measurable t hA)]
    congr 1
    ext w
    simp [v,D,and_comm]
  calc
    _ = ∫⁻ t : Time, ∫⁻ w in {w | (t,w) ∈ D}, f (X.path t w) ∂P ∂positiveTimeLebesgue := by
      apply Kyprianou.Ch10.Exercise102Repair.time_conditioned_occupation_of_history_density P C.tilted X.path hJ
        (fun t => {w | (t,w) ∈ D}) hD (x : ℝ) B hB
      intro t ht
      rw [Kyprianou.Ch10.Bridges.levy_conditioned_test_integral X hX x t ht C hC _
        (measurable_const.indicator hB)]
      apply lintegral_congr
      intro w
      by_cases hw : (t : Mass) < Levy.firstStrictNegative X.path w <;>
        simp [D,hw,Set.indicator_of_mem,Set.indicator_of_notMem]
    _ = ∫⁻ y, f y ∂ν :=
      Kyprianou.Ch10.Bridges.positive_conditioning_potential_transfer positiveTimeLebesgue P v hJ D hmD ν hν f hf
    _ = _ := Kyprianou.Ch10.Exercise102Repair.doob_potential_density (x : ℝ) (NNReal.coe_pos.mpr hx) d hd B hB

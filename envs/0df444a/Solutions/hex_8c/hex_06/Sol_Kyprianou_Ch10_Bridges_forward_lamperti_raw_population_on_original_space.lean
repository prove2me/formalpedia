-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.forward_lamperti_raw_population_on_original_space
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T00:21:09.953421+00:00
-- url     : https://prove2.me/submissions/5302cc0a-bbee-4a1b-8dbc-cae005d2729c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_82.hex_16.Thm_Kyprianou_Ch10_Bridges_forward_lamperti_initial_population

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (ζ : Ω → Mass) (hζ : Measurable ζ) (q : Time)
    (hζlaw : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ q)
    (hJ : Measurable fun p : Time × Ω => X.path p.1 p.2)
    (hf : Measurable fun w t => lampertiForward X ζ w t) :
    ∃ Y : CSBPRaw Ω,
      (∀ x : Time, Y.law x = X.law (x : ℝ)) ∧
      (∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ),
        ∀ t : Time, Y.process t w = lampertiForward X ζ w t) ∧
      ∀ t (w : Ω), X.path 0 w ≤ 0 → Y.process t w = 0 := by
  let Z (t : Time) (w : Ω) :=
    if 0 < X.path 0 w then lampertiForward X ζ w t else 0
  have hZm (t : Time) : Measurable (Z t) :=
    Measurable.ite (measurableSet_lt measurable_const (X.coordinate_measurable 0))
      ((measurable_pi_apply t).comp hf) measurable_const
  have hxMod (x : Time) : ∀ᵐ w ∂X.law (x : ℝ), X.path 0 w = (x : ℝ) := by
    letI := X.probability (x : ℝ)
    exact (mem_ae_iff_prob_eq_one ((X.coordinate_measurable 0)
      (measurableSet_singleton (x : ℝ)))).mpr (X.initial (x : ℝ))
  have hStarts (x : Time) : X.law (x : ℝ) {w | Z 0 w = (x : Mass)} = 1 := by
    letI := X.probability (x : ℝ)
    apply (mem_ae_iff_prob_eq_one (hZm 0 (measurableSet_singleton (x : Mass)))).mp
    by_cases hx : 0 < x
    · have hζae : ∀ᵐ w ∂X.law (x : ℝ), 0 < ζ w := by
        apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hζ)).mpr
        simpa using hζlaw x hx 0
      filter_upwards [hxMod x,hζae] with w hw hwζ
      have hw0 : 0 < X.path 0 w := hw ▸ NNReal.coe_pos.mpr hx
      change Z 0 w = (x : Mass)
      simp only [mem_ofPred_eq,Z,if_pos hw0]
      rw [Kyprianou.Ch10.Bridges.forward_lamperti_initial_population X ζ w hwζ hw0
        (hJ.comp (measurable_id.prodMk measurable_const)) (hX.1 w 0),hw,
        ENNReal.ofReal_coe_nnreal]
    · have hx0 : x = 0 := le_antisymm (not_lt.mp hx) zero_le
      subst x
      filter_upwards [hxMod 0] with w hw
      simp [Z,hw]
  refine ⟨⟨Z,fun x => X.law (x : ℝ),fun x => X.probability (x : ℝ),
    hZm,hStarts⟩,fun _ => rfl,?_,?_⟩
  · intro x hx
    filter_upwards [hxMod x] with w hw
    intro t
    have H : 0 < X.path 0 w := by rw [hw]; exact NNReal.coe_pos.mpr hx
    simp [Z,H]
  · intro t w hw
    simp [Z,not_lt_of_ge hw]

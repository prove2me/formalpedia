-- Prove2me | solution 1 for Mata2024.Bridges.cadlagTimeShiftCapped
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:40:25.184157+00:00
-- url     : https://prove2.me/submissions/9af03724-3ae5-4fce-a1ea-8da6e53a2243

import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (hY : IsCadlag Y) (a T : ℝ≥0) :
    IsCadlag (fun t => Y (min T (a+t))) := by
  intro t
  refine ⟨?_,?_⟩
  · have hc : ContinuousWithinAt (fun s : ℝ≥0 => min T (a+s)) (Ici t) t :=
      (continuous_const.min (continuous_const.add continuous_id)).continuousWithinAt
    have hm : MapsTo (fun s : ℝ≥0 => min T (a+s)) (Ici t) (Ici (min T (a+t))) :=
      fun _ hs => show min T (a+t) ≤ min T _ from min_le_min_left T (add_le_add_right hs _)
    exact ContinuousWithinAt.comp (f := fun s : ℝ≥0 => min T (a+s)) (g := Y)
      ((hY (min T (a+t))).1) hc hm
  · by_cases hh : T < a+t
    · refine ⟨Y T,tendsto_const_nhds.congr' ?_⟩
      have h : Tendsto (fun u : ℝ≥0 => a+u) (𝓝[<] t) (𝓝 (a+t)) :=
        (continuous_const.add continuous_id).continuousWithinAt.tendsto
      filter_upwards [h.eventually (lt_mem_nhds hh)] with s hs
      rw [min_eq_left hs.le]
    · obtain ⟨l,hl⟩ := (hY (a+t)).2
      refine ⟨l,?_⟩
      have hm : Tendsto (fun s : ℝ≥0 => a+s) (𝓝[<] t) (𝓝[<] (a+t)) := by
        apply tendsto_nhdsWithin_iff.mpr
        have H : ∀ᶠ u in 𝓝[<] t, u ∈ Iio t := self_mem_nhdsWithin
        exact ⟨(continuous_const.add continuous_id).continuousWithinAt.tendsto,
          H.mono (fun _ hs => show a+_ < a+t from add_lt_add_right hs _)⟩
      refine (hl.comp hm).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_right ((show a+s ≤ a+t from add_le_add_right hs.le _).trans (le_of_not_gt hh))]
      rfl

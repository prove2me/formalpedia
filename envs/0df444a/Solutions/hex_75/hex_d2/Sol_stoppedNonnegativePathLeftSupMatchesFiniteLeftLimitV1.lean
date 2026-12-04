-- Prove2me | solution 1 for stoppedNonnegativePathLeftSupMatchesFiniteLeftLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:35:00.197667+00:00
-- url     : https://prove2.me/submissions/26db1d60-dc4f-45fc-ac4a-60edc946508d

import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Order.ConditionallyCompleteLattice.Basic
open Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private theorem positiveNNRealLeftNeighborhoodAux (s : NNReal) (hs : 0 < s) :
    (𝓝[<] s).NeBot := by
  have hCast : Tendsto Real.toNNReal (𝓝[<] (s:ℝ)) (𝓝[<] s) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_real_toNNReal.tendsto (s:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Iio (s:ℝ))] with a ha
      change a < (s:ℝ) at ha
      by_cases hz : 0 ≤ a
      · exact (Real.toNNReal_lt_iff_lt_coe hz).2 ha
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hz)]
        exact hs
  letI : (𝓝[<] (s:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  exact hCast.neBot

/-- The extended left envelope of a living monotone path is its
ordinary finite left limit; the right-continuity of the path is
not needed for this left-envelope equality. -/
theorem solution
    (f : NNReal → NNReal) (D : WithTop NNReal) (y s : NNReal)
    (hs : 0 < s) (hD : (s:WithTop NNReal) < D)
    (h : Tendsto f (𝓝[<] s) (𝓝 y)) (hm : Monotone f) :
    (⨆ r : NNReal, if r < s then
      (if (r:WithTop NNReal) < D then (f r:WithTop NNReal) else ⊤)
      else ⊥) = (y:WithTop NNReal) := by
  classical
  let p (t : NNReal) : WithTop NNReal := if (t:WithTop NNReal) < D then f t else ⊤
  have hp : Monotone p := by
    intro u v huv
    by_cases hv : (v:WithTop NNReal) < D
    · have hu := (WithTop.coe_le_coe.mpr huv).trans_lt hv
      simpa only [p,if_pos hu,if_pos hv,WithTop.coe_le_coe] using hm huv
    · have hTop : p v = ⊤ := if_neg hv
      rw [hTop]
      exact le_top
  have hc : Continuous (fun a : NNReal => (a:WithTop NNReal)) := WithTop.continuous_coe
  change (⨆ r : NNReal, if r < s then p r else ⊥) = (y:WithTop NNReal)
  let B := ⨆ r : NNReal, if r < s then p r else ⊥
  haveI : NeBot (𝓝[<] s) := positiveNNRealLeftNeighborhoodAux s hs
  have hJ : ∀ᶠ r in 𝓝[<] s, p r = (f r:WithTop NNReal) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact if_pos ((WithTop.coe_lt_coe.mpr (show r < s from hr)).trans hD)
  have hpT : Tendsto p (𝓝[<] s) (𝓝 (y:WithTop NNReal)) :=
    (hc.continuousAt.tendsto.comp h).congr' (hJ.mono fun _ h => h.symm)
  apply le_antisymm
  · apply iSup_le
    intro r
    by_cases hr : r < s
    · rw [if_pos hr]
      refine ge_of_tendsto hpT ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr)] with u hu
      exact hp (show r < u from hu).le
    · rw [if_neg hr]; exact bot_le
  · refine le_of_tendsto hpT ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hh : r < s := hr
    have he := le_iSup (fun r : NNReal => if r < s then p r else ⊥) r
    simpa only [if_pos hh] using he

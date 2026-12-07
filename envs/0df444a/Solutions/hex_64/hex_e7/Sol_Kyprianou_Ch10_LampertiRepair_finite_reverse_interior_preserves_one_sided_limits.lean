-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.finite_reverse_interior_preserves_one_sided_limits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:22:28.412906+00:00
-- url     : https://prove2.me/submissions/414cd543-efde-46bd-b3d8-cd7e11bc6d6e

import Theorems.hex_b6.hex_5e.Thm_Kyprianou_Ch10_Bridges_extended_clock_inverse_right_continuous
import Theorems.hex_0a.hex_df.Thm_Kyprianou_Ch10_LampertiRepair_strict_occupation_inverse_approaches_from_left
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (Y ℓ : Time → Mass) (A : Time → Mass) (L : Mass)
    (hMono : Monotone A)
    (hYR : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hYL : ∀ t, 0 < t → Tendsto Y (𝓝[<] t) (𝓝 (ℓ t)))
    (hYJ : ∀ t, 0 < t → ℓ t ≤ Y t)
    (hLive : ∀ u : Time, (u : Mass) < L →
      Clock.inverse A (u : Mass) ≠ ⊤ ∧ Y (Clock.inverse A (u : Mass)).toNNReal ≠ ⊤)
    (hBand : ∀ u : Time, 0 < u → (u : Mass) < L →
      let a := (Clock.inverse A (u : Mass)).toNNReal
      0 < a ∧ (∀ r < a, A r < (u : Mass)) ∧ Tendsto A (𝓝[<] a) (𝓝 (u : Mass))) :
    let V (t : Time) := (Y (Clock.inverse A (t : Mass)).toNNReal).toReal
    let Vleft (t : Time) := (ℓ (Clock.inverse A (t : Mass)).toNNReal).toReal
    (∀ t : Time, (t : Mass) < L → ContinuousWithinAt V (Ici t) t) ∧
    ∀ t : Time, 0 < t → (t : Mass) < L →
      Tendsto V (𝓝[<] t) (𝓝 (Vleft t)) ∧ Vleft t ≤ V t := by
  let θ (u : Time) := Clock.inverse A (u : Mass)
  let V (u : Time) := (Y (θ u).toNNReal).toReal
  let Vleft (u : Time) := (ℓ (θ u).toNNReal).toReal
  refine ⟨?_,?_⟩
  · intro t hL
    have hc : ContinuousWithinAt θ (Ici t) t := by
      apply (Kyprianou.Ch10.Bridges.extended_clock_inverse_right_continuous A (t : Mass)).comp
        ENNReal.continuous_coe.continuousWithinAt
      exact fun r hr => ENNReal.coe_le_coe.mpr hr
    have hm : Monotone θ := by
      intro u v huv
      exact sInf_le_sInf (fun _ hw => ⟨hw.1,(ENNReal.coe_le_coe.mpr huv).trans_lt hw.2⟩)
    have hNear : ∀ᶠ u : Time in 𝓝[≥] t, (u : Mass) < L :=
      nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds hL))
    have hθ : Tendsto (fun u => (θ u).toNNReal) (𝓝[≥] t) (𝓝[≥] (θ t).toNNReal) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(ENNReal.tendsto_toNNReal (hLive t hL).1).comp hc.tendsto,?_⟩
      filter_upwards [self_mem_nhdsWithin,hNear] with u hu huL
      exact ENNReal.toNNReal_mono (hLive u huL).1 (hm hu)
    exact (ENNReal.tendsto_toReal (hLive t hL).2).comp ((hYR (θ t).toNNReal).tendsto.comp hθ)
  · intro t ht hL
    obtain ⟨hPos,hBelow,hA⟩ := hBand t ht hL
    have hθ := (Kyprianou.Ch10.LampertiRepair.strict_occupation_inverse_approaches_from_left A (θ t).toNNReal t hPos hMono hBelow hA).2
    have hj := hYJ (θ t).toNNReal hPos
    have hfin : ℓ (θ t).toNNReal ≠ ⊤ := ne_top_of_le_ne_top (hLive t hL).2 hj
    exact ⟨(ENNReal.tendsto_toReal hfin).comp ((hYL (θ t).toNNReal hPos).comp hθ),
      ENNReal.toReal_mono (hLive t hL).2 hj⟩

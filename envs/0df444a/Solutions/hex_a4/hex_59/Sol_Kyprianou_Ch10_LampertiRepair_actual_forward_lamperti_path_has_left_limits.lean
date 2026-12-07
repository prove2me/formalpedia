-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_path_has_left_limits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:51:48.944172+00:00
-- url     : https://prove2.me/submissions/8928b022-cd59-489f-9b82-000da6fa1ffd

import Theorems.hex_7e.hex_8b.Thm_Kyprianou_Ch10_LampertiRepair_finite_left_clock_preserves_path_left_limit
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Monotone

open Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (hB : ∀ t : Time, Clock.inverse (Clock.reciprocal X.path w) (t : Mass) ≤
      Levy.firstStrictNegative X.path w)
    (hEsc : ∀ t : Time, kill w = ⊤ →
      Clock.inverse (Clock.reciprocal X.path w) (t : Mass) = ⊤ →
        Tendsto (fun s : Time => X.path s w) atTop atTop)
    (t : Time) (ht : 0 < t) :
    ∃ l : Mass, Tendsto (lampertiForward X kill w) (𝓝[Iio t] t) (𝓝 l) := by
  let A := Clock.reciprocal X.path w
  let θ (s : Time) := Clock.inverse A (s : Mass)
  let τ := Levy.firstStrictNegative X.path w
  let K (s : Time) := kill w ≠ ⊤ ∧ kill w ≤ θ s
  let E (s : Time) := τ ≠ ⊤ ∧ τ ≤ θ s
  let F (s : Time) : Mass :=
    if K s then ⊤ else if E s then 0 else if θ s = ⊤ then ⊤
    else ENNReal.ofReal (X.path (θ s).toNNReal w)
  change ∃ l : Mass, Tendsto F (𝓝[Iio t] t) (𝓝 l)
  have hMon : Monotone θ := fun _ _ hab =>
    sInf_le_sInf (fun _ hz => ⟨hz.1,(ENNReal.coe_le_coe.mpr hab).trans_lt hz.2⟩)
  by_cases hk : ∃ s < t, K s
  · obtain ⟨s,hs,hK⟩ := hk
    refine ⟨⊤,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hs] with v hv
    have H : K v := ⟨hK.1,hK.2.trans (hMon hv.1.le)⟩
    simp [F,H]
  by_cases he : ∃ s < t, E s
  · obtain ⟨s,hs,hE⟩ := he
    refine ⟨0,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hs] with v hv
    have H : E v := ⟨hE.1,hE.2.trans (hMon hv.1.le)⟩
    have hK : ¬ K v := fun h => hk ⟨v,hv.2,h⟩
    simp [F,H,hK]
  by_cases hh : ∃ s < t, θ s = ⊤
  · obtain ⟨s,hs,hS⟩ := hh
    refine ⟨⊤,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hs] with v hv
    have hV : θ v = ⊤ := top_unique (hS ▸ hMon hv.1.le)
    have hK : ¬ K v := fun h => hk ⟨v,hv.2,h⟩
    have hE : ¬ E v := fun h => he ⟨v,hv.2,h⟩
    simp [F,hV,hK,hE]
  have hIn : ∀ᶠ s in 𝓝[Iio t] t, s < t := self_mem_nhdsWithin
  have hEq : F =ᶠ[𝓝[Iio t] t] fun s => ENNReal.ofReal (X.path (θ s).toNNReal w) := by
    filter_upwards [hIn] with s hs
    have hK : ¬ K s := fun h => hk ⟨s,hs,h⟩
    have hE : ¬ E s := fun h => he ⟨s,hs,h⟩
    have hS : θ s ≠ ⊤ := fun h => hh ⟨s,hs,h⟩
    simp [F,hK,hE,hS]
  let b := sSup (θ '' Iio t)
  have hθ : Tendsto θ (𝓝[Iio t] t) (𝓝 b) := hMon.tendsto_nhdsLT t
  by_cases hb : b = ⊤
  · have hθt : θ t = ⊤ := top_unique (hb ▸ sSup_le (by
      rintro _ ⟨s,hs,rfl⟩
      exact hMon hs.le) : (⊤ : Mass) ≤ θ t)
    have hkill : kill w = ⊤ := by
      by_contra hn
      have hAll : b ≤ kill w := by
        apply sSup_le
        rintro _ ⟨s,hs,rfl⟩
        exact (lt_of_not_ge (fun h => hk ⟨s,hs,hn,h⟩)).le
      exact hn (top_unique (hb ▸ hAll))
    have hRest : Tendsto (fun s : Time => (θ s).toNNReal) (𝓝[Iio t] t) atTop := by
      apply ENNReal.tendsto_coe_nhds_top.mp
      rw [hb] at hθ
      apply hθ.congr'
      filter_upwards [hIn] with s hs
      exact (ENNReal.coe_toNNReal (fun h => hh ⟨s,hs,h⟩)).symm
    have hFin := ENNReal.tendsto_ofReal_atTop.comp ((hEsc t hkill hθt).comp hRest)
    exact ⟨⊤,hFin.congr' (hEq.mono fun _ h => h.symm)⟩
  · obtain ⟨l,hl⟩ := Kyprianou.Ch10.LampertiRepair.finite_left_clock_preserves_path_left_limit θ hMon t ht b hb rfl
      (fun s => X.path s w) (fun s => X.leftLimit s w) (X.left_limit_correct w)
    have hFin := (ENNReal.continuous_ofReal.tendsto l).comp hl
    exact ⟨ENNReal.ofReal l,hFin.congr' (hEq.mono fun _ h => h.symm)⟩


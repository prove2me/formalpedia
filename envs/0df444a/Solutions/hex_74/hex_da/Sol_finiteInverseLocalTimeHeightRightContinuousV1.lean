-- Prove2me | solution 1 for finiteInverseLocalTimeHeightRightContinuousV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:38:40.67461+00:00
-- url     : https://prove2.me/submissions/7028564a-89dd-411f-a828-49f39089e8d4

import Mathlib
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} (L : NNReal → Ω → NNReal) (X : NNReal → Ω → ℝ) (w : Ω)
    (hM : ∀ t, ContinuousWithinAt (fun s => runningMaximum X s w) (Ici t) t)
    (r : NNReal) (hR : inverseLocalTime L r w ≠ ⊤) :
    ContinuousWithinAt (fun q => runningMaximum X ((inverseLocalTime L q w).untopD 0) w)
      (Ici r) r := by
  let T := fun q => inverseLocalTime L q w
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hR
  have hInvLE (q u : NNReal) (h : q < L u w) : T q ≤ (u : WithTop NNReal) :=
    sInf_le ⟨u,h,rfl⟩
  have hW (b : WithTop NNReal) (hb : T r < b) :
      ∃ u : NNReal, r < L u w ∧ (u : WithTop NNReal) < b := by
    change sInf ((fun u : NNReal => (u : WithTop NNReal)) '' {u | r < L u w}) < b at hb
    obtain ⟨_,⟨u,hu,rfl⟩,hb'⟩ := sInf_lt_iff.mp hb
    exact ⟨u,hu,hb'⟩
  obtain ⟨u,hu,_⟩ := hW ⊤ (lt_top_iff_ne_top.mpr hR)
  have hSurv : ∀ᶠ s in 𝓝[Ici r] r, T s ≠ ⊤ := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hu)] with s hs
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (hInvLE s u hs)
  have hLower : ∀ᶠ s in 𝓝[Ici r] r, a ≤ (T s).untopD 0 := by
    filter_upwards [hSurv, (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[Ici r] r, s ∈ Ici r)] with s hfin hs
    have hm : T r ≤ T s := sInf_le_sInf fun _ ⟨v,hv,he⟩ => ⟨v,show r < L v w from (show r ≤ s from hs).trans_lt hv,he⟩
    obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp hfin
    change (a : WithTop NNReal) = T r at ha
    rw [← ha,← hb,WithTop.coe_le_coe] at hm
    simpa only [← hb,WithTop.untopD_coe] using hm
  have hLim : Tendsto (fun s => (T s).untopD 0) (𝓝[Ici r] r) (𝓝[Ici a] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_order.2 ⟨?_,?_⟩,hLower⟩
    · intro b hb
      filter_upwards [hLower] with s hs using hb.trans_le hs
    · intro b hb
      have hb' : T r < (b : WithTop NNReal) := by
        change (a : WithTop NNReal) = T r at ha
        rw [← ha,WithTop.coe_lt_coe]
        exact hb
      obtain ⟨v,hv,hvb⟩ := hW b hb'
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hv)] with s hs
      have ht := hInvLE s v hs
      obtain ⟨c,hc⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
      rw [← hc, WithTop.untopD_coe]
      exact WithTop.coe_lt_coe.mp (lt_of_le_of_lt (hc ▸ ht) hvb)
  change (a : WithTop NNReal) = T r at ha
  change Tendsto (fun s => runningMaximum X ((T s).untopD 0) w)
    (𝓝[Ici r] r) (𝓝 (runningMaximum X ((T r).untopD 0) w))
  rw [← ha,WithTop.untopD_coe]
  have hMw : Tendsto (fun v : NNReal => runningMaximum X v w) (𝓝[Ici a] a)
      (𝓝 (runningMaximum X a w)) := hM a
  have hcom := hMw.comp hLim
  exact hcom

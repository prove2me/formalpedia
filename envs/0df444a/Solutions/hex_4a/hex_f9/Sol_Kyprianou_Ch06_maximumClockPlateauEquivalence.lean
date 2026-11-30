-- Prove2me | solution 1 for Kyprianou.Ch06.maximumClockPlateauEquivalence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:25:47.417238+00:00
-- url     : https://prove2.me/submissions/ac566681-01de-485e-a233-e0d19ac78678

import Theorems.hex_2b.hex_9f.Thm_Kyprianou_Ch06_maximumConstantInsideClockPlateau
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- The clock and maximum have identical constant intervals if rational inverse epochs restart upwards. -/
theorem solution {Omega : Type} (X : NNReal → Omega → ℝ)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (hr : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hm : Monotone (fun t => L t w)) (hc : Continuous (fun t => L t w))
    (hM : Continuous (fun t => runningMaximum X t w))
    (hsupp : HasLocalTimeSupportAtMaximum X L w)
    (hInv : ∀ q : ℚ, let s := Real.toNNReal (q:ℝ)
      inverseLocalTime L s w ≠ ⊤ →
      let u := (inverseLocalTime L s w).untopD 0
      X u w = runningMaximum X u w ∧
        ∀ eps : NNReal, 0 < eps → ∃ r : NNReal, r < eps ∧ X u w < X (u+r) w) :
    ∀ a b : NNReal, a ≤ b →
      (L a w = L b w ↔ runningMaximum X a w = runningMaximum X b w) := by
  have hmono (a b : NNReal) (hab : a ≤ b) :
      runningMaximum X a w ≤ runningMaximum X b w := by
    apply csSup_le_csSup (hb b)
    · exact ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
    · exact image_mono (Icc_subset_Icc_right hab)
  intro a b hab
  constructor
  · intro he
    by_cases hab' : a = b
    · simp [hab']
    have hlt : a < b := lt_of_le_of_ne hab hab'
    have hEv : ∀ᶠ t in nhdsWithin b (Iio b), runningMaximum X t w = runningMaximum X a w := by
      have hnear : ∀ᶠ t in nhdsWithin b (Iio b), a < t :=
        nhdsWithin_le_nhds (eventually_gt_nhds hlt)
      filter_upwards [hnear,self_mem_nhdsWithin] with t hat htb
      exact maximumConstantInsideClockPlateau X L w hr hb hsupp a t b hat.le htb he
    haveI : NeBot (nhdsWithin b (Iio b)) := by
      exact nhdsWithin_Iio_neBot' ⟨a,hlt⟩ le_rfl
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hEv.mono fun _ h => h.symm))
      hM.continuousAt.continuousWithinAt
  · intro he
    apply le_antisymm (hm hab)
    by_contra! hlt
    obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hlt)
    let s := Real.toNNReal (q:ℝ)
    have hq0 : 0 ≤ (q:ℝ) := (NNReal.coe_nonneg _).trans hq1.le
    have hs1 : L a w < s := NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ hq0]; exact hq1)
    have hs2 : s < L b w := NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ hq0]; exact hq2)
    obtain ⟨r,hsr,hrb⟩ := exists_between hs2
    obtain ⟨v,hv,hLv⟩ := intermediate_value_Icc hab hc.continuousOn
      (show r ∈ Icc (L a w) (L b w) from ⟨hs1.le.trans hsr.le,hrb.le⟩)
    have hvb : v < b := lt_of_le_of_ne hv.2 (by intro h; subst v; change L b w = r at hLv; rw [hLv] at hrb; exact (lt_irrefl _) hrb)
    let T := inverseLocalTime L s w
    have hTle : T ≤ (v : WithTop NNReal) := by
      unfold T inverseLocalTime
      exact sInf_le ⟨v,by change s < L v w; change L v w = r at hLv; rw [hLv]; exact hsr,rfl⟩
    have hTfin : T ≠ ⊤ := ne_of_lt (hTle.trans_lt (WithTop.coe_lt_top _))
    let u := T.untopD 0
    have hu : T = (u : WithTop NNReal) := by
      cases h : T with
      | top => exact (hTfin h).elim
      | coe t =>
        change (t:WithTop NNReal) = (((T.untopD (0:NNReal)):NNReal):WithTop NNReal)
        rw [h]; rfl
    have hau : a ≤ u := by
      have hh : (a:WithTop NNReal) ≤ T := by
        unfold T inverseLocalTime
        apply le_sInf
        rintro _ ⟨z,hz,rfl⟩
        apply WithTop.coe_le_coe.mpr
        by_contra! hza
        exact (not_lt_of_ge ((hm hza.le).trans hs1.le)) hz
      rw [hu] at hh
      exact WithTop.coe_le_coe.mp hh
    have hub : u < b := (WithTop.coe_le_coe.mp (hu ▸ hTle)).trans_lt hvb
    obtain ⟨hcontact,hup⟩ := hInv q hTfin
    have hMu : runningMaximum X u w = runningMaximum X b w :=
      le_antisymm (hmono u b hub.le) (he ▸ hmono a u hau)
    obtain ⟨z,hz,hupz⟩ := hup (b-u) (tsub_pos_of_lt hub)
    have htime : u+z ≤ b := by
      have hh := add_le_add_right hz.le u
      rwa [add_tsub_cancel_of_le hub.le] at hh
    have hle : X (u+z) w ≤ runningMaximum X b w :=
      le_csSup (hb b) ⟨u+z,⟨zero_le,htime⟩,rfl⟩
    exact (not_lt_of_ge (hcontact.trans hMu ▸ hle)) hupz

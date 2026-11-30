-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousInverseContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:27:53.393388+00:00
-- url     : https://prove2.me/submissions/e22d2948-59f2-44f0-8d39-7c7c02850479

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Ω : Type} (X : NNReal → Ω → Real)
    (L : NNReal → Ω → NNReal) (w : Ω)
    (hX : ∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hm : Monotone (fun t => L t w))
    (hsupp : HasLocalTimeSupportAtMaximum X L w)
    (s u : NNReal) (hu : inverseLocalTime L s w = (u : WithTop NNReal))
    (hLu : L u w = s) :
    X u w = runningMaximum X u w := by
  have hdom : X u w ≤ runningMaximum X u w :=
    le_csSup (hb u) ⟨u,⟨zero_le,le_rfl⟩,rfl⟩
  apply le_antisymm hdom
  by_contra! hn
  have hsup : Monotone (fun t => runningMaximum X t w) := by
    intro t v htv
    change sSup ((fun r => X r w) '' Icc 0 t) ≤ sSup ((fun r => X r w) '' Icc 0 v)
    apply csSup_le
    · exact ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
    · rintro _ ⟨r,hr,rfl⟩
      exact le_csSup (hb v) ⟨r,⟨hr.1,hr.2.trans htv⟩,rfl⟩
  have hp := (hX u).preimage_mem_nhdsWithin (Iio_mem_nhds hn)
  obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  obtain ⟨b,hub,hvb⟩ := exists_Ico_subset_of_mem_nhds hV ⟨u+1,by simp⟩
  have hno : MaximumContactTimes X w ⊆ (Ioo u b)ᶜ := by
    intro t ht htb
    have hlt : X t w < runningMaximum X u w :=
      hsub ⟨hvb ⟨htb.1.le,htb.2⟩,htb.1.le⟩
    change X t w = runningMaximum X t w at ht
    rw [ht] at hlt
    exact (not_lt_of_ge (hsup htb.1.le)) hlt
  obtain ⟨c,huc,hcb⟩ := exists_between hub
  have hc : s < L c w := by
    by_contra! h
    have he : (c : WithTop NNReal) ≤ inverseLocalTime L s w := by
      apply le_sInf
      rintro _ ⟨t,ht,rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun htc =>
        (not_lt_of_ge ((hm htc.le).trans h)) ht))
    rw [hu] at he
    exact (not_le_of_gt huc) (WithTop.coe_le_coe.mp he)
  obtain ⟨f,hf,hs⟩ := hsupp
  let μ := f.measure + ENNReal.ofReal (L 0 w : Real) • Measure.dirac (0 : NNReal)
  have hs' : μ.support ⊆ (Ioo u b)ᶜ := by
    change (f.measure + ENNReal.ofReal (L 0 w : Real) •
      Measure.dirac 0).support ⊆ _
    rw [hs]
    exact closure_minimal hno isOpen_Ioo.isClosed_compl
  have hnull : μ (Ioc u c) = 0 := by
    apply le_antisymm _ bot_le
    calc
      μ (Ioc u c) ≤ μ μ.supportᶜ := measure_mono (by
        intro t ht hts
        exact (hs' hts) ⟨ht.1,ht.2.trans_lt hcb⟩)
      _ = 0 := Measure.measure_compl_support
  have hpositive : 0 < f.measure (Ioc u c) := by
    rw [StieltjesFunction.measure_Ioc,hf,hf,hLu]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (by exact_mod_cast hc))
  have hle : f.measure (Ioc u c) ≤ μ (Ioc u c) := by
    change f.measure (Ioc u c) ≤ (f.measure + _ ) (Ioc u c)
    rw [Measure.add_apply]
    exact le_self_add
  exact (ne_of_gt (hpositive.trans_le hle)) hnull

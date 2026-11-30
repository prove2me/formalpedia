-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.firstIncreaseFromFlatClockIsContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:11:58.040305+00:00
-- url     : https://prove2.me/submissions/4ccd0652-9d3e-4345-a4fd-e87bad3b889c

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (hX : ∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hm : Monotone (fun t => L t w))
    (hflat : ∀ a b : NNReal, a ≤ b →
      (MaximumContactTimes X w ∩ Ioc a b = ∅) → L a w = L b w)
    (u : NNReal) (hu : inverseLocalTime L 0 w = (u : WithTop NNReal))
    (hLu : L u w = 0) :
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
  obtain ⟨c,huc,hcb⟩ := exists_between hub
  have hno : MaximumContactTimes X w ∩ Ioc u c = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hlt : X t w < runningMaximum X u w :=
      hsub ⟨hvb ⟨ht.2.1.le,ht.2.2.trans_lt hcb⟩,ht.2.1.le⟩
    have he : X t w = runningMaximum X t w := ht.1
    rw [he] at hlt
    exact (not_lt_of_ge (hsup ht.2.1.le)) hlt
  have hcz : L c w = 0 := (hflat u c huc.le hno).symm.trans hLu
  have he : (c : WithTop NNReal) ≤ inverseLocalTime L 0 w := by
    apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun htc =>
      (not_lt_of_ge ((hm htc.le).trans_eq hcz)) ht))
  rw [hu] at he
  exact (not_le_of_gt huc) (WithTop.coe_le_coe.mp he)

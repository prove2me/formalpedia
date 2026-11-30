-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.clockPrefixOccupationFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:12:21.882516+00:00
-- url     : https://prove2.me/submissions/c7647dbd-d95e-4a6a-9a55-2ea12bbc8496

import Theorems.hex_c6.hex_02.Thm_Kyprianou_Ch06_WorkerC_maximumContactClosureDifferenceCountable
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Nonatomic maximum-contact occupation up to a deterministic horizon
is a measurable functional of the clock prefix alone. -/
theorem solution (mu : Measure NNReal) [SFinite mu] [NullSingletonClass mu]
    (t : NNReal) :
    ∃ G : (Iic t → NNReal) → ENNReal, Measurable G ∧
      ∀ {Omega : Type} (X : NNReal → Omega → Real)
        (L : NNReal → Omega → NNReal) (w : Omega),
        (∀ r, ContinuousWithinAt (fun u => X u w) (Ici r) r) →
        (∀ r, BddAbove ((fun u => X u w) '' Icc 0 r)) →
        HasLocalTimeSupportAtMaximum X L w →
        G (fun u => L u.val w) = mu (MaximumContactTimes X w ∩ Icc 0 t) := by
  classical
  obtain ⟨D,hDc,hDd⟩ := exists_countable_dense NNReal
  let J := D ∩ Iic t
  letI : Countable J := (hDc.mono inter_subset_left).to_subtype
  let E := (Iic t → NNReal)
  let j (p : J) : Iic t := ⟨p.val,p.property.2⟩
  let U : Set (E × NNReal) :=
    ⋃ p : J, ⋃ q : J, {z | z.1 (j p) = z.1 (j q) ∧ z.2 ∈ Ioo p.val q.val}
  have hU : MeasurableSet U := by
    apply MeasurableSet.iUnion
    intro p
    apply MeasurableSet.iUnion
    intro q
    exact (measurableSet_eq_fun ((measurable_pi_apply (j p)).comp measurable_fst)
      ((measurable_pi_apply (j q)).comp measurable_fst)).inter (measurable_snd measurableSet_Ioo)
  let A : Set (E × NNReal) := {z | z.2 ∈ Ioo 0 t} ∩ Uᶜ
  have hA : MeasurableSet A := (measurable_snd measurableSet_Ioo).inter hU.compl
  let G (z : E) := mu (Prod.mk z ⁻¹' A)
  refine ⟨G,measurable_measure_prodMk_left hA,?_⟩
  intro Omega X L w hx hb hl
  let C := MaximumContactTimes X w
  let z : E := fun u => L u.val w
  let H := Prod.mk z ⁻¹' A
  have hC : C ∩ Ioo 0 t ⊆ H := by
    rintro u ⟨hu,hut⟩
    refine ⟨hut,?_⟩
    intro hU'
    obtain ⟨p,hp⟩ := mem_iUnion.mp hU'
    obtain ⟨q,hq⟩ := mem_iUnion.mp hp
    exact (Kyprianou.Ch06.Bridges.clockPlateauInteriorNoContactV2 X L w
      p.val u q.val (L p.val w) hq.2.1 hq.2.2 ⟨rfl,hq.1.symm⟩ hl) hu
  have hH : H ⊆ closure C ∩ Ioo 0 t := by
    rintro u ⟨hu,hnot⟩
    refine ⟨?_,hu⟩
    by_contra hnc
    let W := (closure C)ᶜ ∩ Ioo 0 t
    have hW : W ∈ nhds u := (isClosed_closure.isOpen_compl.inter isOpen_Ioo).mem_nhds ⟨hnc,hu⟩
    obtain ⟨a,b,hab,hsub⟩ := (mem_nhds_iff_exists_Ioo_subset'
      ⟨0,hu.1⟩ ⟨t,hu.2⟩).mp hW
    obtain ⟨p,hpD,hp⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hab.1)
    obtain ⟨q,hqD,hq⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hab.2)
    have hpW := hsub (show p ∈ Ioo a b from ⟨hp.1,hp.2.trans hab.2⟩)
    have hqW := hsub (show q ∈ Ioo a b from ⟨hab.1.trans hq.1,hq.2⟩)
    let p' : J := ⟨p,hpD,hpW.2.2.le⟩
    let q' : J := ⟨q,hqD,hqW.2.2.le⟩
    obtain ⟨f,hf,hs⟩ := hl
    let nu := f.measure + ENNReal.ofReal (L 0 w : Real) • Measure.dirac 0
    have hnull : nu (Ioc p q) = 0 := by
      apply measure_mono_null (t := nu.supportᶜ) _ Measure.measure_compl_support
      intro v hv hvs
      change (f.measure + ENNReal.ofReal (L 0 w : Real) • Measure.dirac 0).support = closure C at hs
      change v ∈ (f.measure + ENNReal.ofReal (L 0 w : Real) • Measure.dirac 0).support at hvs
      rw [hs] at hvs
      exact (hsub ⟨hp.1.trans hv.1,hv.2.trans_lt hq.2⟩).1 hvs
    have hle : f.measure (Ioc p q) ≤ nu (Ioc p q) := by
      change f.measure (Ioc p q) ≤ (f.measure + _) (Ioc p q)
      rw [Measure.add_apply]
      exact le_self_add
    have hz : f.measure (Ioc p q) = 0 := le_antisymm (hle.trans_eq hnull) bot_le
    rw [StieltjesFunction.measure_Ioc,hf,hf] at hz
    have hqp : L q w ≤ L p w := by exact_mod_cast sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hz)
    have hpq : L p w ≤ L q w := by
      have h := f.mono (hp.2.trans hq.1).le
      rw [hf,hf] at h
      exact_mod_cast h
    apply hnot
    exact mem_iUnion.mpr ⟨p',mem_iUnion.mpr ⟨q',⟨le_antisymm hpq hqp,hp.2,hq.1⟩⟩⟩
  have hboundary : (closure C \ C).Countable :=
    Kyprianou.Ch06.WorkerC.maximumContactClosureDifferenceCountable X w hx hb
  have hsmall : mu (closure C \ C) = 0 := hboundary.measure_zero mu
  have he : C ∩ Icc 0 t ⊆ H ∪ ({0,t} : Set NNReal) := by
    intro u hu
    by_cases h0 : u = 0
    · exact Or.inr (by simp [h0])
    by_cases ht : u = t
    · exact Or.inr (by simp [ht])
    exact Or.inl (hC ⟨hu.1,lt_of_le_of_ne hu.2.1 (Ne.symm h0),lt_of_le_of_ne hu.2.2 ht⟩)
  have he' : H ⊆ (C ∩ Icc 0 t) ∪ (closure C \ C) := by
    intro u hu
    have h := hH hu
    by_cases hc : u ∈ C
    · exact Or.inl ⟨hc,h.2.1.le,h.2.2.le⟩
    · exact Or.inr ⟨h.1,hc⟩
  have hz : mu ({0,t} : Set NNReal) = 0 :=
    ((Set.finite_singleton t).insert 0).countable.measure_zero mu
  change mu H = mu (C ∩ Icc 0 t)
  apply le_antisymm
  · calc
      mu H ≤ mu ((C ∩ Icc 0 t) ∪ (closure C \ C)) := measure_mono he'
      _ ≤ mu (C ∩ Icc 0 t) := by simpa [hsmall] using measure_union_le (C ∩ Icc 0 t) (closure C \ C) (μ := mu)
  · calc
      mu (C ∩ Icc 0 t) ≤ mu (H ∪ ({0,t} : Set NNReal)) := measure_mono he
      _ ≤ mu H := by simpa [hz] using measure_union_le H ({0,t} : Set NNReal) (μ := mu)

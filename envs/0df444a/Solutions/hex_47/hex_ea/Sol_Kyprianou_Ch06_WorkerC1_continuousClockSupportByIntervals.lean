-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.continuousClockSupportByIntervals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:11:53.955279+00:00
-- url     : https://prove2.me/submissions/76fee586-c8da-4b1e-9323-d29d67353b72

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
    (C : Set NNReal) (h0 : 0 ∈ C)
    (L : NNReal → NNReal) (hc : Continuous L) (hm : Monotone L)
    (hz : L 0 = 0)
    (hflat : ∀ a b : NNReal, a ≤ b → (C ∩ Ioc a b = ∅) → L a = L b)
    (hpos : ∀ a b : NNReal, a < b → (C ∩ Ico a b).Nonempty → L a < L b) :
    ∃ f : StieltjesFunction NNReal, (∀ t, f t = (L t : Real)) ∧
      (f.measure + ENNReal.ofReal (L 0 : Real) • Measure.dirac 0).support = closure C := by
  classical
  let f : StieltjesFunction NNReal :=
    ⟨fun t => (L t : Real),fun a b hab => by exact_mod_cast hm hab,
      fun t => NNReal.continuous_coe.continuousAt.comp_continuousWithinAt hc.continuousAt.continuousWithinAt⟩
  refine ⟨f,fun _ => rfl,?_⟩
  have hμ : f.measure + ENNReal.ofReal (L 0 : Real) • Measure.dirac 0 = f.measure := by
    simp [hz]
  rw [hμ]
  have hI (a b : NNReal) : f.measure (Ioc a b) =
      ENNReal.ofReal ((L b : Real) - (L a : Real)) := StieltjesFunction.measure_Ioc _ _ _
  apply subset_antisymm
  · intro t ht
    by_contra hn
    have ht0 : t ≠ 0 := fun he => hn (he ▸ subset_closure h0)
    let U := (closure C)ᶜ
    have hU : U ∈ nhds t := isClosed_closure.isOpen_compl.mem_nhds hn
    obtain ⟨a,b,hab,hsub⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨0,bot_lt_iff_ne_bot.mpr ht0⟩
        ⟨t+1,by simp⟩).mp hU
    obtain ⟨v,htv,hvb⟩ := exists_between hab.2
    have he : C ∩ Ioc a v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (hsub ⟨hx.2.1,hx.2.2.trans_lt hvb⟩) (subset_closure hx.1)
    have hnull : f.measure (Ioc a v) = 0 := by
      rw [hI,hflat a v (hab.1.le.trans htv.le) he]
      simp
    have hnhds : Ioc a v ∈ nhds t :=
      Filter.mem_of_superset (Ioo_mem_nhds hab.1 htv) Ioo_subset_Ioc_self
    exact (ne_of_gt ((Measure.mem_support_iff_forall t).mp ht _ hnhds)) hnull
  · apply closure_minimal _ f.measure.isClosed_support
    intro t ht
    apply (Measure.mem_support_iff_forall t).mpr
    intro U hU
    obtain ⟨b,htb,hsub⟩ := exists_Ico_subset_of_mem_nhds hU ⟨t+1,by simp⟩
    obtain ⟨v,htv,hvb⟩ := exists_between htb
    have hlt := hpos t v htv ⟨t,ht,le_rfl,htv⟩
    have hμpos : 0 < f.measure (Ioc t v) := by
      rw [hI]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (by exact_mod_cast hlt))
    exact hμpos.trans_le (measure_mono (fun r hr => hsub ⟨hr.1.le,hr.2.trans_lt hvb⟩))

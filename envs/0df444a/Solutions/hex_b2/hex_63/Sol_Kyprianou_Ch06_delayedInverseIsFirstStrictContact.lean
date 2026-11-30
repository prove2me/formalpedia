-- Prove2me | solution 1 for Kyprianou.Ch06.delayedInverseIsFirstStrictContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:44:23.231141+00:00
-- url     : https://prove2.me/submissions/7c14cf95-bc0d-4b83-9792-e7c31ae8cc7d

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A strict increase beyond a sampled level is the first strictly later contact. -/
theorem solution {Omega : Type} (X : NNReal → Omega → ℝ)
    (L : NNReal → Omega → NNReal) (w : Omega) (a : NNReal)
    (hm : Monotone (fun t => L t w))
    (hs : HasLocalTimeSupportAtMaximum X L w) :
    inverseLocalTime L (L a w) w =
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t | a < t ∧ t ∈ MaximumContactTimes X w}) := by
  obtain ⟨f,hf,hsupp⟩ := hs
  let μ := f.measure + ENNReal.ofReal (L 0 w : ℝ) • Measure.dirac (0 : NNReal)
  have he : μ.support = closure (MaximumContactTimes X w) := hsupp
  have hiff (t : NNReal) :
      inverseLocalTime L (L a w) w < (t : WithTop NNReal) ↔
      ∃ u : NNReal, a < u ∧ u < t ∧ u ∈ MaximumContactTimes X w := by
    constructor
    · intro ht
      obtain ⟨_,⟨v,hv,rfl⟩,hvt⟩ := sInf_lt_iff.mp ht
      have hv' : L a w < L v w := hv
      have hvt' := WithTop.coe_lt_coe.mp hvt
      have hav : a < v := lt_of_not_ge fun h => (not_lt_of_ge (hm h)) hv'
      by_contra! hno
      have hc : MaximumContactTimes X w ⊆ (Ioo a t)ᶜ := by
        intro u hu hmem
        exact hno u hmem.1 hmem.2 hu
      have hsub : μ.support ⊆ (Ioo a t)ᶜ := by
        rw [he]
        exact closure_minimal hc isOpen_Ioo.isClosed_compl
      have hnull : μ (Ioc a v) = 0 := by
        apply le_antisymm _ bot_le
        calc
          μ (Ioc a v) ≤ μ μ.supportᶜ :=
            measure_mono fun u hu hs => hsub hs ⟨hu.1,hu.2.trans_lt hvt'⟩
          _ = 0 := Measure.measure_compl_support
      have hfnull : f.measure (Ioc a v) = 0 := by
        apply le_antisymm _ bot_le
        calc
          f.measure (Ioc a v) ≤ μ (Ioc a v) := by
            simp only [μ,Measure.add_apply]
            exact le_self_add
          _ = 0 := hnull
      rw [StieltjesFunction.measure_Ioc,hf,hf] at hfnull
      exact (not_lt_of_ge (ENNReal.ofReal_eq_zero.mp hfnull))
        (sub_pos.mpr (by exact_mod_cast hv'))
    · rintro ⟨u,hau,hut,hu⟩
      obtain ⟨v,huv,hvt⟩ := exists_between hut
      have hmem : u ∈ μ.support := by rw [he]; exact subset_closure hu
      have hpos : 0 < μ (Ioo a v) :=
        (Measure.mem_support_iff_forall u).mp hmem _ (Ioo_mem_nhds hau huv)
      have hpos' : 0 < μ (Ioc a v) :=
        hpos.trans_le (measure_mono Ioo_subset_Ioc_self)
      have hdirac : Measure.dirac (0 : NNReal) (Ioc a v) = 0 := by
        rw [Measure.dirac_apply' _ measurableSet_Ioc]
        simp [show ¬ a < 0 from not_lt_of_ge zero_le]
      have hfpos : 0 < f.measure (Ioc a v) := by
        simpa [μ,Measure.add_apply,Measure.smul_apply,hdirac] using hpos'
      rw [StieltjesFunction.measure_Ioc,hf,hf] at hfpos
      have hv : L a w < L v w := by
        exact_mod_cast sub_pos.mp (ENNReal.ofReal_pos.mp hfpos)
      have hle : inverseLocalTime L (L a w) w ≤ (v : WithTop NNReal) := by
        unfold inverseLocalTime
        exact sInf_le ⟨v,hv,rfl⟩
      exact hle.trans_lt (WithTop.coe_lt_coe.mpr hvt)
  apply eq_of_forall_gt_iff
  intro c
  cases c using WithTop.recTopCoe with
  | coe t =>
    rw [hiff]
    constructor
    · rintro ⟨u,hu,ht,hc⟩
      exact sInf_lt_iff.mpr ⟨(u:WithTop NNReal),⟨u,⟨hu,hc⟩,rfl⟩,WithTop.coe_lt_coe.mpr ht⟩
    · intro h
      obtain ⟨_,⟨u,hu,rfl⟩,hut⟩ := sInf_lt_iff.mp h
      exact ⟨u,hu.1,WithTop.coe_lt_coe.mp hut,hu.2⟩
  | top =>
    constructor
    · intro h
      obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt h)
      have hh : inverseLocalTime L (L a w) w < ((r+1 : NNReal):WithTop NNReal) := by
        rw [← hr]
        exact WithTop.coe_lt_coe.mpr (by simp)
      obtain ⟨u,hu,_,hc⟩ := (hiff (r+1)).mp hh
      have hle : sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t | a < t ∧ t ∈ MaximumContactTimes X w}) ≤ (u:WithTop NNReal) :=
        sInf_le ⟨u,⟨hu,hc⟩,rfl⟩
      exact hle.trans_lt (WithTop.coe_lt_top u)
    · intro h
      obtain ⟨_,⟨u,hu,rfl⟩,_⟩ := sInf_lt_iff.mp h
      have hh : inverseLocalTime L (L a w) w < ((u+1:NNReal):WithTop NNReal) :=
        (hiff (u+1)).mpr ⟨u,hu.1,by simp,hu.2⟩
      exact lt_trans hh (WithTop.coe_lt_top (u+1))

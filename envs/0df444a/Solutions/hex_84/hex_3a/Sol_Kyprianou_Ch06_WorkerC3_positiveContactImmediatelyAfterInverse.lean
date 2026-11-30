-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.positiveContactImmediatelyAfterInverse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T08:12:21.678786+00:00
-- url     : https://prove2.me/submissions/eee6d914-4eca-4dc6-a5c4-ec5e99b44a3b

import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_e9.hex_42.Thm_Kyprianou_Ch06_WorkerC_noncontactClockImageCountable
import Theorems.hex_c6.hex_02.Thm_Kyprianou_Ch06_WorkerC_maximumContactClosureDifferenceCountable
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A finite inverse of a continuous supported maximum clock has an actual
maximum contact in every right neighbourhood. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (hX : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hm : Monotone (fun t => L t w)) (hc : Continuous (fun t => L t w))
    (h0 : L 0 w = 0) (hs : HasLocalTimeSupportAtMaximum X L w)
    (s a : NNReal) (hfin : inverseLocalTime L s w ≠ ⊤)
    (hlt : inverseLocalTime L s w < (a : WithTop NNReal)) :
    ∃ t, t ∈ Ioo ((inverseLocalTime L s w).untopD 0) a ∧
      t ∈ MaximumContactTimes X w := by
  classical
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hInv : inverseLocalTime L s w = (u : WithTop NNReal) := hu.symm
  have hlev := (WorkerC.continuousInverseRestart L w hm hc h0 s u hInv).1
  have hA : {v : NNReal | s < L v w}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have htop : inverseLocalTime L s w = ⊤ := by
      unfold inverseLocalTime
      rw [h,Set.image_empty,sInf_empty]
    exact hfin htop
  have hbridge : inverseLocalTime L s w =
      ((sInf {v : NNReal | s < L v w} : NNReal) : WithTop NNReal) := by
    unfold inverseLocalTime
    exact (WithTop.coe_sInf' hA ⟨0,by intro v hv; exact zero_le⟩).symm
  have hlt' : sInf {v : NNReal | s < L v w} < a :=
    WithTop.coe_lt_coe.mp (hbridge ▸ hlt)
  obtain ⟨v,hv,hva⟩ := exists_lt_of_csInf_lt hA hlt'
  have hCa : s < L a w := by
    exact lt_of_lt_of_le hv (hm hva.le)
  obtain ⟨f,hf,hsupp⟩ := hs
  have hSupp : f.measure.support = closure (MaximumContactTimes X w) := by
    simpa [h0] using hsupp
  have hAtom (x : NNReal) : f.measure {x} = 0 := by
    rw [StieltjesFunction.measure_singleton,hf x]
    have hPath : (fun t : NNReal => (f t : Real)) =
        fun t => (L t w : Real) := funext hf
    have hcontL : ContinuousWithinAt (fun t : NNReal => (L t w : Real)) (Iic x) x :=
      (NNReal.continuous_coe.comp hc).continuousAt.continuousWithinAt
    have hleft : Function.leftLim (fun t : NNReal => (f t : Real)) x =
        (L x w : Real) := by
      rw [hPath]
      exact hcontL.leftLim_eq
    rw [hleft]
    simp
  letI : NullSingletonClass f.measure := ⟨hAtom⟩
  have hCount := WorkerC.maximumContactClosureDifferenceCountable X w hX hb
  have hInterval : 0 < f.measure (Ioc u a) := by
    rw [f.measure_Ioc,hf a,hf u,hlev]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (by exact_mod_cast hCa))
  by_contra! hNo
  let D := closure (MaximumContactTimes X w) \ MaximumContactTimes X w
  let U := f.measure.supportᶜ ∪ D
  have hSub : Ioc u a ⊆ U ∪ {a} := by
    intro t ht
    by_cases hta : t = a
    · exact Or.inr (mem_singleton_iff.mpr hta)
    · have htu : (inverseLocalTime L s w).untopD 0 < t := by
        simpa only [hInv,WithTop.untopD_coe] using ht.1
      have hta' : t < a := lt_of_le_of_ne ht.2 hta
      have hnot : t ∉ MaximumContactTimes X w := hNo t ⟨htu,hta'⟩
      by_cases hspt : t ∈ f.measure.support
      · rw [hSupp] at hspt
        exact Or.inl (Or.inr ⟨hspt,hnot⟩)
      · exact Or.inl (Or.inl (by simpa [U,D,mem_compl_iff] using hspt))
  have hnullD : f.measure D = 0 := hCount.measure_zero f.measure
  have hSuppNull : f.measure (f.measure.supportᶜ) = 0 :=
    Measure.measure_compl_support
  have hU0 : f.measure U = 0 := by
    apply le_antisymm _ bot_le
    calc
      f.measure U = f.measure (f.measure.supportᶜ ∪ D) := rfl
      _ ≤ f.measure (f.measure.supportᶜ) + f.measure D := measure_union_le _ _
      _ = 0 := by rw [hSuppNull,hnullD]; simp
  have hnull : f.measure (Ioc u a) = 0 := by
    apply le_antisymm _ bot_le
    calc
      f.measure (Ioc u a) ≤ f.measure (U ∪ {a}) := measure_mono hSub
      _ ≤ f.measure U + f.measure {a} := measure_union_le _ _
      _ = 0 := by rw [hU0,hAtom]; simp
  exact (ne_of_gt hInterval) hnull

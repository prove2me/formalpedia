-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousLadderSurvivalMultiplicative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:07:11.046671+00:00
-- url     : https://prove2.me/submissions/24649ec3-c348-4155-9ce1-6f3d83fed9f0

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (s t : NNReal) :
    P {w | inverseLocalTime L (s+t) w ≠ ⊤} =
      P {w | inverseLocalTime L s w ≠ ⊤} *
        P {w | inverseLocalTime L t w ≠ ⊤} := by
  classical
  let T : Omega → WithTop NNReal := fun w => inverseLocalTime L s w
  let path := NNReal → Real × Real × NNReal
  let B : Set path := ⋃ n : Nat, {z | t < (z (n : NNReal)).2.2}
  have hB : MeasurableSet B := MeasurableSet.iUnion fun n =>
    measurableSet_lt measurable_const (measurable_pi_apply (n : NNReal)).snd.snd
  have hFin (w : Omega) (r : NNReal) :
      inverseLocalTime L r w ≠ ⊤ ↔ ∃ u : NNReal, r < L u w := by
    rw [← (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 r]
    constructor
    · intro h
      by_contra! hn
      exact (not_le_of_gt h) (sSup_le (by
        rintro _ ⟨u,_,rfl⟩
        change (L u w : WithTop NNReal) ≤ (r : WithTop NNReal)
        exact WithTop.coe_le_coe.mpr (hn u)))
    · rintro ⟨u,hu⟩
      exact (WithTop.coe_lt_coe.mpr hu).trans_le (le_sSup ⟨u,mem_univ _,rfl⟩)
  have hGood : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧ L 0 w = 0 ∧
      ∀ u : NNReal, T w = (u : WithTop NNReal) →
        L u w = s ∧ X u w = runningMaximum X u w := by
    filter_upwards [hCont,hL.2.2.2.1,hX.2.2.2.2] with w hc hl hx
    refine ⟨hl.2.1,hc.2,?_⟩
    intro u hu
    have hb (v : NNReal) : BddAbove ((fun z : NNReal => X z w) '' Icc 0 v) := by
      have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun z => X z w) (fun z => (hx z).1) (fun z => by
          rcases (hx z).2 with h | h
          · subst z
            exact ⟨X 0 w,by simp⟩
          · exact h) v
      obtain ⟨b,hb⟩ := h
      exact ⟨b,fun y ⟨v,hv,hy⟩ => hy ▸ hb ⟨⟨v,hv⟩,rfl⟩⟩
    have hlevel := (Kyprianou.Ch06.WorkerC.continuousInverseRestart L w hl.2.1
      hc.1 hc.2 s u hu).1
    exact ⟨hlevel,Kyprianou.Ch06.WorkerC.continuousInverseContact X L w
      (fun z => (hx z).1) hb hl.2.1 hl.2.2 s u hu hlevel⟩
  have hBad : P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
      runningMaximum X ((T w).untopD 0) w} = 0 := by
    rw [← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hGood] with w hw
    apply propext
    change (T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
      runningMaximum X ((T w).untopD 0) w) ↔ False
    constructor
    · rintro ⟨hf,hn⟩
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
      exact hn (by simpa only [← hu,WithTop.untopD_coe] using (hw.2.2 u hu.symm).2)
    · exact False.elim
  have hOrig : {w | OriginalLocalTimeTriple X L w ∈ B} =ᵐ[P]
      {w | inverseLocalTime L t w ≠ ⊤} := by
    filter_upwards [hGood] with w hw
    apply propext
    change OriginalLocalTimeTriple X L w ∈ B ↔ inverseLocalTime L t w ≠ ⊤
    rw [hFin]
    unfold B
    rw [mem_iUnion]
    change (∃ n : Nat, t < L (n : NNReal) w - L 0 w) ↔ _
    simp only [hw.2.1,tsub_zero]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨n,hn⟩
    · rintro ⟨u,hu⟩
      obtain ⟨n,hn⟩ := exists_nat_ge u
      exact ⟨n,hu.trans_le (hw.1 hn)⟩
  have hShift : {w | T w ≠ ⊤ ∧ w ∈ (univ : Set Omega) ∧
        ShiftedLocalTimeTriple X L T w ∈ B} =ᵐ[P]
      {w | inverseLocalTime L (s+t) w ≠ ⊤} := by
    filter_upwards [hGood] with w hw
    apply propext
    change (T w ≠ ⊤ ∧ w ∈ (univ : Set Omega) ∧ ShiftedLocalTimeTriple X L T w ∈ B) ↔
      inverseLocalTime L (s+t) w ≠ ⊤
    constructor
    · rintro ⟨hf,_,hmem⟩
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
      have hlevel := (hw.2.2 u hu.symm).1
      have hclock (n : Nat) : (ShiftedLocalTimeTriple X L T w (n : NNReal)).2.2 =
          L (u+(n : NNReal)) w-s := by
        rw [ShiftedLocalTimeTriple,if_neg hf,← hu,WithTop.untopD_coe,hlevel]
      have he : ∃ n : Nat, t < L (u+(n : NNReal)) w-s := by
        unfold B at hmem
        rw [mem_iUnion] at hmem
        obtain ⟨n,hn⟩ := hmem
        change t < (ShiftedLocalTimeTriple X L T w (n : NNReal)).2.2 at hn
        rw [hclock] at hn
        exact ⟨n,hn⟩
      obtain ⟨n,hn⟩ := he
      exact (hFin w (s+t)).mpr ⟨u+n,by simpa [add_comm] using (lt_tsub_iff_right.mp hn)⟩
    · intro hv
      obtain ⟨v,hv⟩ := (hFin w (s+t)).mp hv
      have hf : T w ≠ ⊤ := (hFin w s).mpr ⟨v,lt_of_le_of_lt (le_self_add) hv⟩
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
      have hlevel := (hw.2.2 u hu.symm).1
      obtain ⟨n,hn⟩ := exists_nat_ge v
      have hl : s+t < L (u+(n : NNReal)) w := hv.trans_le (hw.1 (hn.trans le_add_self))
      refine ⟨hf,mem_univ _,?_⟩
      unfold B
      rw [mem_iUnion]
      refine ⟨n,?_⟩
      change t < (ShiftedLocalTimeTriple X L T w (n : NNReal)).2.2
      rw [ShiftedLocalTimeTriple,if_neg hf,← hu,WithTop.untopD_coe,hlevel]
      exact lt_tsub_iff_right.mpr (by simpa [add_comm] using hl)
  have h := hL.2.2.2.2.2.1 T
    (Kyprianou.Ch06.inverseLocalTimeStoppingTimesComplete P F X L hL hComplete s).1
    hBad univ (@MeasurableSet.univ Omega (InformationAtStop F T)) B hB
  rw [measure_congr hShift,measure_congr hOrig] at h
  simpa [T] using h

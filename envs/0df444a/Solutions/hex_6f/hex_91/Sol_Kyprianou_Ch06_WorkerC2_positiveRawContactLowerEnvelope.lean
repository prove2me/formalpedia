-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.positiveRawContactLowerEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:25:27.179743+00:00
-- url     : https://prove2.me/submissions/113a2683-4243-4859-97e7-7b2c65f7bd03

import Theorems.hex_75.hex_35.Thm_Kyprianou_Ch06_WorkerC1_canonicalDelayedContactOnCompleteSpace
import Theorems.hex_d3.hex_42.Thm_Kyprianou_Ch06_WorkerC1_strictContactInfimumFromWeakRationalInfima
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- A measurable positive first-contact lower envelope valid on every bounded right-continuous path. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hIr : IsIrregularFor P X 0 (Ici 0)) :
    ∃ H : (NNReal → Real) → WithTop NNReal,
      Measurable H ∧ P {w | H (fun t => X t w) = 0} = 0 ∧
      ∀ (z : NNReal → Real),
        (∀ t, ContinuousWithinAt z (Ici t) t) →
        (∀ t, BddAbove (z '' Icc 0 t)) →
        ∀ r : NNReal, 0 < r → z r = sSup (z '' Icc 0 r) →
          H z ≤ (r : WithTop NNReal) := by
  classical
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense NNReal
  let D0 := insert 0 D
  have hD0c : D0.Countable := hDc.insert 0
  have hD0d : Dense D0 := hDd.mono (Set.subset_insert _ _)
  have hD00 : (0 : NNReal) ∈ D0 := Set.mem_insert _ _
  let g (t : NNReal) (z : NNReal → Real) : Real :=
    max (⨆ u : {u : NNReal // u ∈ D0 ∧ u ≤ t}, z u.1) (z t)
  let W (a : NNReal) (n : Nat) (z : NNReal → Real) : WithTop NNReal := ⨅ q : ℚ≥0,
    if a ≤ (q : NNReal) ∧ -(1 / ((n : Real)+1)) < z (q : NNReal) - g (q : NNReal) z
    then ((q : NNReal) : WithTop NNReal) else ⊤
  let G (a : NNReal) (z : NNReal → Real) := ⨆ n, W a n z
  let H (z : NNReal → Real) : WithTop NNReal := ⨅ q : ℚ≥0,
    if 0 < (q : NNReal) then G q z else ⊤
  have hG (a : NNReal) := Kyprianou.Ch06.WorkerC1.canonicalDelayedContactOnCompleteSpace
    P X hX a D0 hD0c hD0d hD00
  have hGm (a : NNReal) : Measurable (G a) := (hG a).1
  have hGe : ∀ᵐ w ∂P, ∀ q : ℚ≥0, G q (fun t => X t w) =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | (q : NNReal) ≤ r ∧ X r w = runningMaximum X r w}) := by
    apply ae_all_iff.mpr
    intro q
    filter_upwards [(hG (q : NNReal)).2] with w hw
    exact hw.1
  refine ⟨H,?_,?_,?_⟩
  · apply Measurable.iInf
    intro q
    by_cases hq : 0 < (q : NNReal)
    · simpa only [H,hq,if_true] using hGm (q : NNReal)
    · simp [hq,measurable_const]
  · have hBound : ∀ᵐ w ∂P,
        firstEntranceTime X 0 (Ici 0) w ≤ H (fun t => X t w) := by
      filter_upwards [hGe,hX.2.1,hX.2.2.2.2] with w hg h0 hc
      let C : Set NNReal := {r | X r w = runningMaximum X r w}
      have he : H (fun t => X t w) =
          sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | 0 < r ∧ r ∈ C}) := by
        have he := Kyprianou.Ch06.WorkerC1.strictContactInfimumFromWeakRationalInfima C 0
        simp only [WithTop.coe_pos] at he
        rw [he]
        simp only [H,hg]
        rfl
      rw [he]
      apply le_sInf
      rintro _ ⟨r,hr,rfl⟩
      have hb : BddAbove ((fun t => X t w) '' Icc 0 r) := by
        obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
          (fun t => X t w) (fun t => (hc t).1) (fun t => by
            rcases (hc t).2 with ht | ht
            · subst t; exact ⟨X 0 w,by simp⟩
            · exact ht) r
        exact ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
      have hxr : 0 ≤ X r w := by
        rw [hr.2]
        rw [← h0]
        exact le_csSup hb ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
      exact sInf_le ⟨r,⟨hr.1,by simpa using hxr⟩,rfl⟩
    have hZero : P {w | H (fun t => X t w) = 0} =
        P ({w | H (fun t => X t w) = 0} ∩ {w | firstEntranceTime X 0 (Ici 0) w = 0}) := by
      apply measure_congr
      filter_upwards [hBound] with w hw
      apply propext
      change H (fun t => X t w) = 0 ↔
        H (fun t => X t w) = 0 ∧ firstEntranceTime X 0 (Ici 0) w = 0
      exact ⟨fun h => ⟨h,le_antisymm (hw.trans_eq h) bot_le⟩,And.left⟩
    rw [hZero]
    exact measure_mono_null inter_subset_right hIr
  · intro z hr hb r hpos hc
    let S (t : NNReal) := sSup (z '' Icc 0 t)
    have hge (t : NNReal) : g t z = S t := by
      change g t z = sSup (z '' Icc 0 t)
      rw [Set.image_eq_range]
      exact (AvramDividend.Classical.dense_timeSup_with_endpoint z hr D0 hD0d hD00 t
        (by simpa [Set.image_eq_range] using hb t)).symm
    have hMono : Monotone S := by
      intro a b hab
      apply csSup_le
      · exact ⟨z 0,0,⟨le_rfl,zero_le⟩,rfl⟩
      · rintro _ ⟨v,hv,rfl⟩
        exact le_csSup (hb b) ⟨v,⟨hv.1,hv.2.trans hab⟩,rfl⟩
    have hdom (t : NNReal) : z t ≤ S t :=
      le_csSup (hb t) ⟨t,⟨zero_le,le_rfl⟩,rfl⟩
    have hrepr (t : NNReal) : S t = ⨆ u : Icc (0 : NNReal) t, z u.1 := by
      change sSup (z '' Icc 0 t) = _
      rw [Set.image_eq_range]
      rfl
    have hSr := AvramDividend.Classical.runningSup_right_continuous_of_right_continuous
      z S hMono hdom hrepr hr
    obtain ⟨a,ha,har,_⟩ :=
      AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
        (fun _ : NNReal => (1 : Real)) 0 r hpos zero_lt_one continuousWithinAt_const
    have hH := iInf_le (fun q : ℚ≥0 => if 0 < (q : NNReal) then G q z else ⊤) a
    rw [if_pos ha] at hH
    apply hH.trans
    apply iSup_le
    intro n
    change W a n z ≤ (r : WithTop NNReal)
    by_contra! hn
    obtain ⟨b,hrb,hbW⟩ := exists_between hn
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hbW.trans_le le_top))
    have hrv : r < v := WithTop.coe_lt_coe.mp (hrb.trans_eq hv.symm)
    let K : Real := -(1 / ((n : Real)+1))
    have hp : 0 < z r - S r - K := by
      change z r - sSup (z '' Icc 0 r) - K > 0
      rw [← hc,sub_self]
      dsimp [K]
      rw [zero_sub,neg_neg]
      exact one_div_pos.mpr (by positivity)
    obtain ⟨q,hrq,hqv,hq⟩ :=
      AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
        (fun t => z t - S t - K) r v hrv hp
        (((hr r).sub (hSr r)).sub continuousWithinAt_const)
    have hle := iInf_le (fun q : ℚ≥0 =>
      if (a : NNReal) ≤ (q : NNReal) ∧ K < z (q : NNReal) - g (q : NNReal) z
      then ((q : NNReal) : WithTop NNReal) else ⊤) q
    rw [if_pos ⟨har.le.trans hrq.le,by rw [hge]; exact sub_pos.mp hq⟩] at hle
    exact (not_lt_of_ge hle) ((WithTop.coe_lt_coe.mpr hqv).trans_eq hv |>.trans hbW)

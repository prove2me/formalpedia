-- Prove2me | solution 1 for Kyprianou.Ch06.rationalInverseStoppingTimeModification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:55:19.892431+00:00
-- url     : https://prove2.me/submissions/236688b6-c142-4175-b1a2-d426a236f1e3

import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- Rational strict clock inverse is a stopping time without completeness and agrees with the actual inverse almost surely. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hF : IsFiltration F) (hR : IsRightContinuousFiltration F)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hpath : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => L u w) (Ici t) t)
    (s : NNReal) :
    ∃ T : Omega → WithTop NNReal, IsStopTime F T ∧
      T =ᵐ[P] inverseLocalTime L s := by
  let T (w : Omega) := sInf ((fun q : ℚ≥0 => ((q:NNReal):WithTop NNReal)) ''
      {q | s < L (q:NNReal) w})
  have hlt (r : NNReal) (w : Omega) :
      T w < (r:WithTop NNReal) ↔ ∃ q : ℚ≥0, (q:NNReal) < r ∧ s < L (q:NNReal) w := by
    unfold T
    constructor
    · intro h
      obtain ⟨_,⟨q,hq,rfl⟩,hqr⟩ := sInf_lt_iff.mp h
      exact ⟨q,WithTop.coe_lt_coe.mp hqr,hq⟩
    · rintro ⟨q,hqr,hq⟩
      exact (sInf_le (show ((q:NNReal):WithTop NNReal) ∈ ((fun q : ℚ≥0 => ((q:NNReal):WithTop NNReal)) '' {q | s < L (q:NNReal) w}) from ⟨q,hq,rfl⟩)).trans_lt
        (WithTop.coe_lt_coe.mpr hqr)
  have hltmeas (r u : NNReal) (hru : r ≤ u) :
      @MeasurableSet Omega (F u) {w | T w < (r : WithTop NNReal)} := by
    have he : {w | T w < (r:WithTop NNReal)} =
        ⋃ q : ℚ≥0, {w | (q:NNReal) < r ∧ s < L (q:NNReal) w} := by
      ext w
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion,hlt]
    rw [he]
    apply MeasurableSet.iUnion
    intro q
    by_cases hq : (q:NNReal) < r
    · simp only [hq,true_and]
      exact measurableSet_lt measurable_const
        ((hA (q:NNReal)).mono (hF.1 (hq.le.trans hru)) le_rfl)
    · simp [hq]
  have hstop : IsStopTime F T := by
    intro t
    rw [hR t]
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro u
    have he : {w | T w ≤ (t : WithTop NNReal)} =
        ⋂ q : ℚ≥0, {w | t < (q : NNReal) → (q : NNReal) < u.1 →
          T w < ((q : NNReal) : WithTop NNReal)} := by
      ext w
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      constructor
      · intro hw q htq hqu
        exact hw.trans_lt (WithTop.coe_lt_coe.mpr htq)
      · intro hw
        by_contra! hn
        have hu : (t : WithTop NNReal) < (u.1 : WithTop NNReal) :=
          WithTop.coe_lt_coe.mpr u.2
        obtain ⟨v,hv,hvlt⟩ := exists_between (lt_min hn hu)
        have hvtop : v ≠ ⊤ := ne_of_lt (hvlt.trans_le le_top)
        obtain ⟨r,rfl⟩ := WithTop.ne_top_iff_exists.mp hvtop
        obtain ⟨q,htq,hqr,_⟩ :=
          AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
            (fun _ : NNReal => (1 : Real)) t r (WithTop.coe_lt_coe.mp hv)
            zero_lt_one continuousWithinAt_const
        have hqu : (q : NNReal) < u.1 :=
          hqr.trans (WithTop.coe_lt_coe.mp (lt_min_iff.mp hvlt).2)
        exact (not_lt_of_gt ((WithTop.coe_lt_coe.mpr hqr).trans
          (lt_min_iff.mp hvlt).1)) (hw q htq hqu)
    rw [he]
    apply MeasurableSet.iInter
    intro q
    by_cases hq : t < (q : NNReal) ∧ (q : NNReal) < u.1
    · simp only [hq.1,hq.2,true_implies]
      exact hltmeas (q : NNReal) u.1 hq.2.le
    · have he : {w : Omega | t < (q : NNReal) → (q : NNReal) < u.1 →
          T w < ((q : NNReal) : WithTop NNReal)} = univ := by
        ext w
        simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
        exact fun h1 h2 => (hq ⟨h1,h2⟩).elim
      rw [he]
      exact @MeasurableSet.univ Omega (F u.1)
  refine ⟨T,hstop,?_⟩
  filter_upwards [hpath] with w hw
  apply le_antisymm
  · by_contra! hn
    obtain ⟨r,hr,hrT⟩ := exists_between hn
    have hrtop : r ≠ ⊤ := ne_of_lt (hrT.trans_le le_top)
    obtain ⟨u,rfl⟩ := WithTop.ne_top_iff_exists.mp hrtop
    unfold inverseLocalTime at hr
    obtain ⟨_,⟨v,hv,rfl⟩,hvu⟩ := sInf_lt_iff.mp hr
    have hc : ContinuousWithinAt (fun z => (L z w:ℝ)-(s:ℝ)) (Ici v) v :=
      ((NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hw v))).sub continuousWithinAt_const
    obtain ⟨q,hvq,hqu,hq⟩ :=
      AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
        (fun z => (L z w:ℝ)-(s:ℝ)) v u (WithTop.coe_lt_coe.mp hvu)
        (sub_pos.mpr (NNReal.coe_lt_coe.mpr hv)) hc
    exact (not_lt_of_gt hrT) ((hlt u w).mpr ⟨q,hqu,
      NNReal.coe_lt_coe.mp (sub_pos.mp hq)⟩)
  · unfold T inverseLocalTime
    apply le_sInf
    rintro _ ⟨q,hq,rfl⟩
    exact sInf_le ⟨(q:NNReal),hq,rfl⟩

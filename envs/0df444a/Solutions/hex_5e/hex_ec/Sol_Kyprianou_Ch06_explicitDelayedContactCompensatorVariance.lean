-- Prove2me | solution 1 for Kyprianou.Ch06.explicitDelayedContactCompensatorVariance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:17:02.29613+00:00
-- url     : https://prove2.me/submissions/dba9e920-a02c-4abc-a203-22bb12d3ecf3

import Theorems.hex_94.hex_a7.Thm_Kyprianou_Ch06_clippedContactRewardConditionalMean
import Theorems.hex_55.hex_9d.Thm_Kyprianou_Ch06_greedyDelayedEpochsTwoFiltrations
import Theorems.hex_b2.hex_63.Thm_Kyprianou_Ch06_delayedInverseIsFirstStrictContact
import Theorems.hex_1a.hex_65.Thm_Kyprianou_Ch06_randomStrictDelayedContactStoppingTime
import Theorems.hex_12.hex_61.Thm_AvramDividend_Classical_nnreal_stopping_time_add_const
import Theorems.hex_e6.hex_7d.Thm_Kyprianou_Ch06_delayedContactClippedRewardBounds
import Theorems.hex_61.hex_27.Thm_Kyprianou_Ch06_boundedPredictableRewardSumVariance
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A finite delayed-contact mesh approximates the clock with a bounded
predictable variance and an observable contact-count compensator. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F G : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hG : IsFiltration G) (hGR : IsRightContinuousFiltration G)
    (hC : ∀ a : NNReal, IsStopTime G (fun w =>
      sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | a ≤ t ∧ t ∈ MaximumContactTimes X w})))
    (r d : NNReal) (hd : d ≤ 1) (N : ℕ) (hN : r+d ≤ (N:NNReal)*d)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hInt : Integrable (fun w => (L (r+1) w:ℝ)) P) :
    let U : ℕ → Omega → WithTop NNReal := Nat.rec (fun _ => 0)
      (fun _ A w => sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | A w+(d:WithTop NNReal) < (t:WithTop NNReal) ∧
          t ∈ MaximumContactTimes X w}))
    let a := ∫ w, min delta (L d w:ℝ) ∂P
    let f (w : Omega) := ∑ i ∈ Finset.range N, @ite ℝ (U i w ≤ (r:WithTop NNReal)) (Classical.propDecidable _) a 0
    ∃ Z : Omega → ℝ,
      @Measurable Omega ℝ (G r) inferInstance f ∧
      Measurable Z ∧ Integrable (fun w => (f w-Z w)^2) P ∧
      (∫ w, (f w-Z w)^2 ∂P) ≤ delta * ∫ w, (L (r+1) w:ℝ) ∂P ∧
      ∀ᵐ w ∂P, 0 ≤ Z w ∧ Z w ≤ (L (r+d) w:ℝ) ∧
        ((∀ a : NNReal, a ≤ r →
           (L (a+d) w:ℝ)-(L a w:ℝ) ≤ delta) → (L r w:ℝ) ≤ Z w) := by
  classical
  dsimp only
  have hp : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧
      Continuous (fun t => L t w) ∧ HasLocalTimeSupportAtMaximum X L w := by
    filter_upwards [hCont,hL.2.2.2.1] with w hc hl
    exact ⟨hl.2.1,hc.1,hl.2.2⟩
  have hp0 : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧
      Continuous (fun t => L t w) ∧ L 0 w = 0 := by
    filter_upwards [hCont,hL.2.2.2.1] with w hc hl
    exact ⟨hl.2.1,hc.1,hc.2⟩
  obtain ⟨T,U,hT,hU,hT0,hU0,hsep,hrec⟩ :=
    greedyDelayedEpochsTwoFiltrations P F G hL.1 hL.2.1 hG hGR X L hL.2.2.1 hp hC d
  have hcontact : ∀ᵐ w ∂P, ∀ i, T i w ≠ ⊤ →
      X ((T i w).untopD 0) w = runningMaximum X ((T i w).untopD 0) w := by
    filter_upwards [hp,hCont,hrec,hX.2.2.2.2] with w hw hc hr hx
    have hb (t : NNReal) : BddAbove ((fun u : NNReal => X u w) '' Icc 0 t) := by
      have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun u => (hx u).1) (fun u => by
          rcases (hx u).2 with h | h
          · subst u
            exact ⟨X 0 w,by simp⟩
          · exact h) t
      obtain ⟨b,hb⟩ := h
      exact ⟨b,fun y ⟨v,hv,hy⟩ => hy ▸ hb ⟨⟨v,hv⟩,rfl⟩⟩
    intro i hi
    cases i with
    | zero => simp [hT0,runningMaximum]
    | succ n =>
      have hn : T n w ≠ ⊤ := by
        intro hn
        exact hi (by rw [hr.2 n,if_pos hn])
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hi
      have hInv : inverseLocalTime L (L ((T n w).untopD 0+d) w) w =
          (u:WithTop NNReal) := by rw [hr.2 n,if_neg hn] at hu; exact hu.symm
      have hlev := (WorkerC.continuousInverseRestart L w hw.1 hc.1 hc.2 _ u hInv).1
      rw [← hu,WithTop.untopD_coe]
      exact WorkerC.continuousInverseContact X L w (fun t => (hx t).1) hb
        hw.1 hw.2.2 _ u hInv hlev
  have hbad (i : ℕ) : P {w | T i w ≠ ⊤ ∧ X ((T i w).untopD 0) w ≠
      runningMaximum X ((T i w).untopD 0) w} = 0 := by
    rw [← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hcontact] with w hw
    exact propext (iff_false_intro (fun h => h.2 (hw i h.1)))
  let J (i : ℕ) := InformationAtStop F (T i) ⊓ m
  let a := ∫ w, min delta (L d w:ℝ) ∂P
  let C (i : ℕ) (w : Omega) := if T i w ≤ (r:WithTop NNReal) then a else 0
  let _ : MeasurableSpace Omega := m
  have hh (i : ℕ) := clippedContactRewardConditionalMean P F hL.1 X L
    hL.2.2.1 hp0 hL.2.2.2.2.2.1 (T i) (T (i+1)) (hT i) (hT (i+1))
    (hbad i) d r (hsep i) delta hdelta
  have hJ : ∀ i, J i ≤ J (i+1) := fun i => (hh i).1
  let JJ : Filtration ℕ m := ⟨J,monotone_nat_of_le_succ hJ,fun _ => inf_le_right⟩
  have hCm (i : ℕ) : @Measurable Omega ℝ (J i) inferInstance (C i) := (hh i).2.1
  have hCB (i : ℕ) (w : Omega) : 0 ≤ C i w ∧ C i w ≤ delta := (hh i).2.2.1 w
  choose Y hYm hYB hYeq hMean using fun i => (hh i).2.2.2
  have hYma (i : ℕ) : Measurable (Y i) := (hYm i).mono (JJ.le (i+1)) le_rfl
  have hCma (i : ℕ) : Measurable (C i) := (hCm i).mono (JJ.le i) le_rfl
  have hYLp (i : ℕ) : MemLp (Y i) 2 P := MemLp.of_bound
    (hYma i).aestronglyMeasurable delta (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hYB i w).1]; exact (hYB i w).2)
  have hCLp (i : ℕ) : MemLp (C i) 2 P := MemLp.of_bound
    (hCma i).aestronglyMeasurable delta (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hCB i w).1]; exact (hCB i w).2)
  let V : ℕ → Omega → WithTop NNReal := Nat.rec (fun _ => 0)
      (fun _ A w => sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | A w+(d:WithTop NNReal) < (t:WithTop NNReal) ∧
          t ∈ MaximumContactTimes X w}))
  have hVeq : ∀ᵐ w ∂P, ∀ n, U n w = V n w := by
    filter_upwards [hp,hrec] with w hw hr
    have he (n : ℕ) : T n w = V n w := by
      induction n with
      | zero => simp [hT0,V]
      | succ n ih =>
        rw [hr.2 n]
        change _ = sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
          {t | V n w+(d:WithTop NNReal) < (t:WithTop NNReal) ∧ t ∈ MaximumContactTimes X w})
        rw [← ih]
        by_cases ht : T n w = ⊤
        · rw [if_pos ht,ht,top_add]
          have he : {t : NNReal | (⊤:WithTop NNReal) < (t:WithTop NNReal) ∧
              t ∈ MaximumContactTimes X w} = ∅ := by
            ext t
            change ((⊤:WithTop NNReal) < (t:WithTop NNReal) ∧ t ∈ MaximumContactTimes X w) ↔ False
            exact iff_false_intro (fun h => (not_lt_of_ge le_top) h.1)
          rw [he,image_empty,sInf_empty]
        · rw [if_neg ht]
          obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp ht
          rw [← hu,WithTop.untopD_coe,delayedInverseIsFirstStrictContact X L w (u+d) hw.1 hw.2.2,
            ← WithTop.coe_add]
          simp only [WithTop.coe_lt_coe]
    exact fun n => (hr.1 n).symm.trans (he n)
  let Z (w : Omega) := ∑ i ∈ Finset.range N, Y i w
  let f (w : Omega) := ∑ i ∈ Finset.range N, @ite ℝ (V i w ≤ (r:WithTop NNReal)) (Classical.propDecidable _) a 0
  let W (w : Omega) := ∑ i ∈ Finset.range N, (Y i w-C i w)
  have hVs (i : ℕ) : IsStopTime G (V i) := by
    induction i with
    | zero =>
      intro t
      change @MeasurableSet Omega (G t) {w : Omega | (0:WithTop NNReal) ≤ (t:WithTop NNReal)}
      rw [show {w : Omega | (0:WithTop NNReal) ≤ (t:WithTop NNReal)} = univ from by
        ext w
        exact iff_true_intro (WithTop.coe_le_coe.mpr zero_le)]
      exact MeasurableSet.univ
    | succ i ih =>
      let GG : Filtration NNReal m := ⟨G,hG.1,hG.2⟩
      have hAdd : IsStopTime G (fun w => V i w+(d:WithTop NNReal)) :=
        AvramDividend.Classical.nnreal_stopping_time_add_const
          (show IsStoppingTime GG (V i) from ih) d
      exact randomStrictDelayedContactStoppingTime G hG hGR
        (MaximumContactTimes X) hC (fun w => V i w+(d:WithTop NNReal)) hAdd
  have hf : @Measurable Omega ℝ (G r) inferInstance f := by
    unfold f
    exact Finset.measurable_sum _ (fun i _ => Measurable.ite (hVs i r) measurable_const measurable_const)
  have hZm : Measurable Z := Finset.measurable_sum _ (fun i _ => hYma i)
  have hWlp : MemLp W 2 P := by
    have haux (n : ℕ) : MemLp (fun w => ∑ i ∈ Finset.range n, (Y i w-C i w)) 2 P := by
      induction n with
      | zero => simp
      | succ n ih =>
        have he : (fun w => ∑ i ∈ Finset.range (n+1), (Y i w-C i w)) =
            (fun w => ∑ i ∈ Finset.range n, (Y i w-C i w)) + (Y n-C n) := by
          funext w
          exact Finset.sum_range_succ _ _
        rw [he]
        exact ih.add ((hYLp n).sub (hCLp n))
    exact haux N
  have hZlp : MemLp Z 2 P := by
    have haux (n : ℕ) : MemLp (fun w => ∑ i ∈ Finset.range n, Y i w) 2 P := by
      induction n with
      | zero => simp
      | succ n ih =>
        have he : (fun w => ∑ i ∈ Finset.range (n+1), Y i w) =
            (fun w => ∑ i ∈ Finset.range n, Y i w) + Y n := by
          funext w
          exact Finset.sum_range_succ _ _
        rw [he]
        exact ih.add (hYLp n)
    exact haux N
  have hdiff : ∀ᵐ w ∂P, f w-Z w = -(W w) := by
    filter_upwards [hrec,hVeq] with w hw hv
    have he : f w = ∑ i ∈ Finset.range N, C i w := by
      unfold f C
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hv i,← hw.1 i]
      split <;> simp_all
    rw [he]
    unfold Z W
    rw [Finset.sum_sub_distrib]
    ring
  have hsq : (fun w => (f w-Z w)^2) =ᵐ[P] fun w => (W w)^2 := by
    filter_upwards [hdiff] with w hw
    rw [hw,neg_sq]
  have hbound : ∀ᵐ w ∂P, 0 ≤ Z w ∧ Z w ≤ (L (r+d) w:ℝ) ∧
        ((∀ a : NNReal, a ≤ r →
           (L (a+d) w:ℝ)-(L a w:ℝ) ≤ delta) → (L r w:ℝ) ≤ Z w) := by
    filter_upwards [hp0,hrec,ae_all_iff.mpr hYeq] with w hw hr he
    have hb := delayedContactClippedRewardBounds L w hw.1 hw.2.1 hw.2.2 d r
      (fun i => T i w) (by simp [hT0]) hr.2 N hN delta hdelta
    have hZ : Z w = ∑ i ∈ Finset.range N, if T i w ≤ (r:WithTop NNReal) then
      min delta ((L ((T i w).untopD 0+d) w:ℝ)-(L ((T i w).untopD 0) w:ℝ)) else 0 := by
      unfold Z
      exact Finset.sum_congr rfl (fun i _ => he i)
    rw [hZ]
    exact ⟨Finset.sum_nonneg (fun i _ => (hb.1 i).1),hb.2.1,hb.2.2⟩
  have hZint : Integrable Z P := hZlp.integrable (by norm_num)
  have hmean : (∫ w, Z w ∂P) ≤ ∫ w, (L (r+1) w:ℝ) ∂P := by
    apply integral_mono_ae hZint hInt
    filter_upwards [hbound,hp0] with w hw hpw
    exact hw.2.1.trans (NNReal.coe_le_coe.mpr (hpw.1 (add_le_add_right hd r)))
  have hvar := boundedPredictableRewardSumVariance P JJ Y C delta N hYLp hCLp
    (fun i => (hYm i).stronglyMeasurable) (fun i => (hCm i).stronglyMeasurable)
    hMean (fun i => Eventually.of_forall (hYB i))
  refine ⟨Z,hf,hZm,hWlp.integrable_sq.congr hsq.symm,?_,hbound⟩
  calc
    _ = ∫ w, (W w)^2 ∂P := integral_congr_ae hsq
    _ ≤ delta * ∫ w, Z w ∂P := hvar
    _ ≤ _ := mul_le_mul_of_nonneg_left hmean hdelta

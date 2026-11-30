-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.actualExcursionNoFixedLiveLabelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:14:53.507147+00:00
-- url     : https://prove2.me/submissions/d38e4076-cb94-4113-aa60-f4064f91ad9a

import Mathlib
import Theorems.hex_e1.hex_ef.Thm_Kyprianou_Ch06_ascendingLadderSubordinatorDichotomyV3
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_2c.hex_76.Thm_Kyprianou_Ch06_Bridges_bivariateSubordinatorChronologicalNoFixedJumpV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Deterministic positive labels of the actual inverse clock carry no excursion,
on the event that the clock survives the label. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (t : NNReal) (ht : 0 < t) :
    ∀ᵐ w ∂P, (t : WithTop NNReal) < totalLocalTimeV2 L w →
      excursionInverseClockLeftV2 L t w = excursionInverseClockV2 L t w := by
  classical
  obtain ⟨q,hqm,hq,hqt⟩ := exists_seq_strictMono_tendsto' ht
  have hqLT : Tendsto q atTop (nhdsWithin t (Iio t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqt,Eventually.of_forall fun n => (hq n).2⟩
  let R (s : NNReal) (w : Omega) := inverseLocalTime L s w
  let K (w : Omega) := sSup ((fun s : NNReal => (L s w:WithTop NNReal)) '' univ)
  let A (s : NNReal) (w : Omega) :=
    ((R s w).untopD 0,(runningMaximum X ((R s w).untopD 0) w).toNNReal)
  let B := {w | BddAbove (range (fun s : NNReal => X s w))}
  let Z (w : Omega) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < K w then ((A s w).1,(A s w).2) else (⊤,⊤)
  have hK (w : Omega) : totalLocalTimeV2 L w = K w := by
    rw [totalLocalTimeV2,iSup]
    change sSup (range (fun s : NNReal => (L s w:WithTop NNReal))) = sSup ((fun s : NNReal => (L s w:WithTop NNReal)) '' univ)
    rw [image_univ]
  have hmono (w : Omega) : Monotone (fun s => R s w) :=
    (WorkerC.inverseClockSurvivalAndMonotonicity L w).1
  have hsurv (w : Omega) (s : NNReal) : (s:WithTop NNReal) < K w ↔ R s w ≠ ⊤ :=
    (WorkerC.inverseClockSurvivalAndMonotonicity L w).2 s
  have hfinite (w : Omega) (s : NNReal) (hs : (s:WithTop NNReal) < K w) :
      ((A s w).1 : WithTop NNReal) = R s w := by
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp ((hsurv w s).mp hs)
    change (↑((R s w).untopD 0 : NNReal) : WithTop NNReal) = R s w
    rw [← ha,WithTop.untopD_coe]
  have hleft (w : Omega) : excursionInverseClockLeftV2 L t w =
      ⨆ n : Nat, R (q n) w := by
    rw [excursionInverseClockLeftV2,if_neg ht.ne']
    change sSup ((fun s => R s w) '' {s | s < t}) = _
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨s,hs,rfl⟩
      have hst : s < t := hs
      obtain ⟨n,hn⟩ := ((hqt.eventually (Ioi_mem_nhds hst))).exists
      exact (hmono w (le_of_lt hn)).trans (le_iSup (fun n => R (q n) w) n)
    · apply iSup_le
      intro n
      exact le_sSup ⟨q n,(hq n).2,rfl⟩
  have hsub (hA : IsBivariateSubordinator P A) :
      ∀ᵐ w ∂P, (t:WithTop NNReal) < K w →
        (⨆ n : Nat, R (q n) w) = R t w := by
    filter_upwards [Bridges.bivariateSubordinatorChronologicalNoFixedJumpV2 P A hA t ht] with w hw
    intro hs
    have he (n : Nat) : ((A (q n) w).1 : WithTop NNReal) = R (q n) w :=
      hfinite w _ ((WithTop.coe_lt_coe.mpr (hq n).2).trans hs)
    have hl := WithTop.continuous_coe.continuousAt.tendsto.comp (hw.tendsto.comp hqLT)
    have hl' : Tendsto (fun n : Nat => R (q n) w) atTop (nhds (R t w)) := by
      rw [← hfinite w t hs]
      exact hl.congr (fun n => he n)
    exact le_antisymm (iSup_le fun n => hmono w (hq n).2.le)
      (le_of_tendsto' hl' fun n => le_iSup (fun n => R (q n) w) n)
  have hD := ascendingLadderSubordinatorDichotomyV3 P F X L hX hLocal hComplete hAdapted hIndependentOfPast
  dsimp only at hD
  obtain ⟨hKm,hZm,_,hcases,hUnb,hB⟩ := hD
  have hcore : ∀ᵐ w ∂P, (t:WithTop NNReal) < K w →
      (⨆ n : Nat, R (q n) w) = R t w := by
    rcases hcases with hb | hb
    · exact hsub (hUnb hb).2
    · rcases hB hb with hz | hk
      · exact hsub hz.2.2
      · obtain ⟨rate,hrate,hsurvLaw,Q,hQ,hQA,hQexp,hQind,hfiniteLaw,hLaw⟩ := hk
        letI : IsProbabilityMeasure Q := hQ
        let E : Set (WithTop NNReal × (NNReal → WithTop NNReal × WithTop NNReal)) :=
          {z | (t:WithTop NNReal) < z.1 ∧
            (⨆ n : Nat, (z.2 (q n)).1) ≠ (z.2 t).1}
        have hE : MeasurableSet E := by
          apply (measurableSet_lt measurable_const measurable_fst).inter
          exact (measurableSet_eq_fun (Measurable.iSup fun n =>
            ((measurable_pi_apply (q n)).comp measurable_snd).fst)
            ((measurable_pi_apply t).comp measurable_snd).fst).compl
        let Path := {p : NNReal → NNReal × NNReal //
          p 0 = (0, 0) ∧ Monotone (fun t => (p t).1) ∧ Monotone (fun t => (p t).2) ∧
          ∀ t, ContinuousWithinAt p (Ici t) t ∧
            (t = 0 ∨ ∃ x : NNReal × NNReal, Tendsto p (nhdsWithin t (Iio t)) (nhds x))}
        have hQzero : (Measure.map (fun z : Path × NNReal =>
          ((z.2 : WithTop NNReal), fun s : NNReal => if s < z.2 then
            (((z.1.1 s).1 : WithTop NNReal),((z.1.1 s).2 : WithTop NNReal))
            else (⊤,⊤))) Q) E = 0 := by
          have hmapm : Measurable (fun z : Path × NNReal =>
            ((z.2 : WithTop NNReal), fun s : NNReal => if s < z.2 then
              (((z.1.1 s).1 : WithTop NNReal),((z.1.1 s).2 : WithTop NNReal))
              else (⊤,⊤))) := by
            apply Measurable.prodMk
            · exact measurable_snd.withTop_coe
            · apply measurable_pi_lambda
              intro s
              apply Measurable.ite (measurableSet_lt measurable_const measurable_snd)
              · exact ((hQA.1 s).fst.withTop_coe).prodMk ((hQA.1 s).snd.withTop_coe)
              · exact measurable_const
          rw [Measure.map_apply hmapm hE]
          have hQae : ∀ᵐ z ∂Q, ¬ ((z.2 : WithTop NNReal), fun s : NNReal => if s < z.2 then
              (((z.1.1 s).1 : WithTop NNReal),((z.1.1 s).2 : WithTop NNReal))
              else (⊤,⊤)) ∈ E := by
            filter_upwards [Bridges.bivariateSubordinatorChronologicalNoFixedJumpV2 Q
              (fun s z => z.1.1 s) hQA t ht,hQA.2.2.1] with z hz hmon
            intro hzE
            have htz : t < z.2 := WithTop.coe_lt_coe.mp hzE.1
            have hqz (n : Nat) : q n < z.2 := (hq n).2.trans htz
            apply hzE.2
            change (⨆ n : Nat, (if q n < z.2 then
              (((z.1.1 (q n)).1 : WithTop NNReal),((z.1.1 (q n)).2 : WithTop NNReal))
              else (⊤,⊤)).1) = (if t < z.2 then
              (((z.1.1 t).1 : WithTop NNReal),((z.1.1 t).2 : WithTop NNReal))
              else (⊤,⊤)).1
            rw [if_pos htz]
            have he (n : Nat) : (if q n < z.2 then
              (((z.1.1 (q n)).1 : WithTop NNReal),((z.1.1 (q n)).2 : WithTop NNReal))
              else (⊤,⊤)).1 = ((z.1.1 (q n)).1 : WithTop NNReal) := by rw [if_pos (hqz n)]
            simp_rw [he]
            have hlim := WithTop.continuous_coe.continuousAt.tendsto.comp (hz.tendsto.comp hqLT)
            exact le_antisymm (iSup_le fun n => WithTop.coe_le_coe.mpr (hmon.1 (hq n).2.le))
              (le_of_tendsto' hlim fun n => le_iSup _ n)
          simpa only [not_not,Set.preimage] using (ae_iff.mp hQae)
        have hPzero : P ((fun w => (K w,Z w)) ⁻¹' E) = 0 := by
          rw [← Measure.map_apply (hKm.prodMk hZm) hE]
          rw [show Measure.map (fun w => (K w,Z w)) P = _ from hLaw]
          exact hQzero
        have hPae : ∀ᵐ w ∂P, (K w,Z w) ∉ E := by
          apply ae_iff.mpr
          simpa only [not_not,Set.preimage] using hPzero
        filter_upwards [hPae] with w hw hs
        by_contra hne
        apply hw
        refine ⟨hs,?_⟩
        change (⨆ n : Nat, (Z w (q n)).1) ≠ (Z w t).1
        have hqsurv (n : Nat) : (q n:WithTop NNReal) < K w :=
          (WithTop.coe_lt_coe.mpr (hq n).2).trans hs
        simp only [Z,if_pos hs,hfinite w _ hs]
        have he (n : Nat) : ((if (q n:WithTop NNReal) < K w then
            (((A (q n) w).1 : WithTop NNReal),((A (q n) w).2 : WithTop NNReal)) else (⊤,⊤)).1) = R (q n) w := by
          rw [if_pos (hqsurv n)]
          exact hfinite w _ (hqsurv n)
        simp_rw [he]
        exact hne
  filter_upwards [hcore] with w hw hs
  rw [hleft]
  exact hw (by rwa [← hK])

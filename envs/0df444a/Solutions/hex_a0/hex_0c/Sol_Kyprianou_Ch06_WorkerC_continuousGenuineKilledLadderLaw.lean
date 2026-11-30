-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousGenuineKilledLadderLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:01:57.848302+00:00
-- url     : https://prove2.me/submissions/fb649aed-5597-4993-b10e-d26a266df5ee

import Theorems.hex_1d.hex_d9.Thm_Kyprianou_Ch06_WorkerC_genuineKilledLawFromRegeneration
import Theorems.hex_a3.hex_6b.Thm_Kyprianou_Ch06_WorkerC_continuousKilledLadderStoppedInterface
import Theorems.hex_1c.hex_e5.Thm_Kyprianou_Ch06_WorkerC_continuousFiniteLifetimeRate
import Theorems.hex_01.hex_28.Thm_Kyprianou_Ch06_WorkerC_ladderObservablesMeasurable
import Theorems.hex_27.hex_b3.Thm_Kyprianou_Ch06_WorkerC_ladderStartsAtZeroIncludingKilling
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology symmDiff
set_option autoImplicit false


open Kyprianou.Ch06

/-- The corrected finite-lifetime ladder law for an actual continuous local clock. -/
theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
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
    (hc : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hf : ∀ᵐ w ∂P, sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' Set.univ) ≠ ⊤) :
    let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0, 0) ∧
      Monotone (fun t : NNReal => (p t).1) ∧
      Monotone (fun t : NNReal => (p t).2) ∧
      ∀ t : NNReal, ContinuousWithinAt p (Set.Ici t) t ∧
        (t = 0 ∨ ∃ x : NNReal × NNReal,
          Tendsto p (nhdsWithin t (Set.Iio t)) (nhds x))}
    let totalLocalTime : Omega → WithTop NNReal := fun omega =>
      sSup ((fun t : NNReal => (L t omega : WithTop NNReal)) '' Set.univ)
    let ladder : NNReal → Omega → NNReal × NNReal := fun t omega =>
      ((inverseLocalTime L t omega).untopD 0,
        (runningMaximum X
          ((inverseLocalTime L t omega).untopD 0) omega).toNNReal)
    let killed : Omega → NNReal → WithTop NNReal × WithTop NNReal :=
      fun omega t => if (t : WithTop NNReal) < totalLocalTime omega then
        (((ladder t omega).1 : WithTop NNReal), ((ladder t omega).2 : WithTop NNReal))
      else (⊤, ⊤)
    ∃ q : Real, 0 < q ∧
        (∀ t : NNReal,
          P {omega | (t : WithTop NNReal) < totalLocalTime omega} =
            ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
        ∃ Q : Measure (Path × NNReal),
          IsProbabilityMeasure Q ∧
          IsBivariateSubordinator Q (fun t z => z.1.1 t) ∧
          (∀ t : NNReal,
            Q {z | t < z.2} =
              ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
          (∀ (k : Nat) (times : Fin k → NNReal)
            (A : Fin k → Set (NNReal × NNReal)) (B : Set NNReal),
            (∀ i, MeasurableSet (A i)) → MeasurableSet B →
            Q {z | z.2 ∈ B ∧
              (∀ i : Fin k, z.1.1 (times i) ∈ A i)} =
              Q {z | z.2 ∈ B} *
              Q {z | ∀ i : Fin k, z.1.1 (times i) ∈ A i}) ∧
          (∀ (k : Nat) (times : Fin k → NNReal)
            (A : Fin k → Set (WithTop NNReal × WithTop NNReal)),
            (∀ i, MeasurableSet (A i)) →
            P {omega | ∀ i : Fin k, killed omega (times i) ∈ A i} =
            Q {z | ∀ i : Fin k,
              (if times i < z.2 then
                (((z.1.1 (times i)).1 : WithTop NNReal),
                 ((z.1.1 (times i)).2 : WithTop NNReal))
               else (⊤, ⊤)) ∈ A i}) ∧
          Measure.map (fun omega => (totalLocalTime omega, killed omega)) P =
            Measure.map (fun z : Path × NNReal =>
              ((z.2 : WithTop NNReal), fun t : NNReal =>
                if t < z.2 then
                  (((z.1.1 t).1 : WithTop NNReal), ((z.1.1 t).2 : WithTop NNReal))
                else (⊤, ⊤))) Q := by
  classical
  dsimp only
  let total : Omega → WithTop NNReal := fun w =>
    sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' Set.univ)
  let T : Omega → NNReal := fun w => (total w).untopD 0
  let Y : NNReal → Omega → NNReal × NNReal := fun r w =>
    ((inverseLocalTime L r w).untopD 0,
      (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
  let G : NNReal → MeasurableSpace Omega := fun r => InformationAtStop F (inverseLocalTime L r) ⊓ m
  let S (r : NNReal) : Set Omega := {w | inverseLocalTime L r w ≠ ⊤}
  obtain ⟨hG,hGm,hY,hS,hAnti,hReg⟩ :=
    Kyprianou.Ch06.WorkerC.continuousKilledLadderStoppedInterface P F X L hX hLocal hComplete hAdapted hIndependentOfPast hc
  obtain ⟨hTot,hkilled⟩ := Kyprianou.Ch06.WorkerC.ladderObservablesMeasurable P F X L hX hLocal hComplete hAdapted hIndependentOfPast
  have hTm : Measurable T := (WithTop.measurable_untopD 0).comp hTot
  have hTe : ∀ᵐ w ∂P, (T w : WithTop NNReal) = total w := by
    filter_upwards [hf] with w hw
    dsimp [T]
    change total w ≠ ⊤ at hw
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hw
    rw [← hu,WithTop.untopD_coe]
    rfl
  have heq (r : NNReal) : S r =ᵐ[P] {w | r < T w} := by
    filter_upwards [hTe] with w hw
    change (inverseLocalTime L r w ≠ ⊤) = (r < T w)
    rw [← (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 r]
    change ((r : WithTop NNReal) < total w) = (r < T w)
    rw [← hw]
    exact propext WithTop.coe_lt_coe
  obtain ⟨q,hq,hrate⟩ := Kyprianou.Ch06.WorkerC.continuousFiniteLifetimeRate
    P F X L hX hLocal hComplete hAdapted hIndependentOfPast hc hf
  have hTail (r : NNReal) : P {w | r < T w} = ENNReal.ofReal (Real.exp (-q * (r : Real))) := by
    rw [← hrate r]
    apply measure_congr
    filter_upwards [hTe] with w hw
    change (r < T w) = ((r : WithTop NNReal) < total w)
    rw [← hw]
    exact propext WithTop.coe_lt_coe.symm
  have hT0 : ∀ᵐ w ∂P, 0 < T w := by
    have h := hTail 0
    simp at h
    exact (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hTm)).2 h
  have hPos (r : NNReal) : P {w | r < T w} ≠ 0 := by
    rw [hTail]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  have hS' (r : NNReal) : @MeasurableSet Omega (G r) {w | r < T w} := by
    refine ⟨?_,measurableSet_lt measurable_const hTm⟩
    let N : Set Omega := {w | ¬ ((w ∈ S r) = (w ∈ {v | r < T v}))}
    have hn : P N = 0 := ae_iff.mp (heq r)
    have hNull (A : Set Omega) (hA : P A = 0) :
        @MeasurableSet Omega (InformationAtStop F (inverseLocalTime L r)) A := by
      apply MeasurableSpace.measurableSet_generateFrom
      intro t
      exact hComplete t _ (measure_mono_null inter_subset_left hA)
    let U : Set Omega := {w | r < T w}
    have he : U \ N = S r \ N := by
      ext w
      by_cases hw : w ∈ N
      · simp [hw]
      · have hEq : (w ∈ S r) = (w ∈ U) := by simpa [N,U] using hw
        simp [hw,hEq]
    have hUN : P (U ∩ N) = 0 := measure_mono_null inter_subset_right hn
    have hu : U = (U \ N) ∪ (U ∩ N) := by ext w; simp
    change @MeasurableSet Omega (InformationAtStop F (inverseLocalTime L r)) U
    rw [hu,he]
    letI : MeasurableSpace Omega := InformationAtStop F (inverseLocalTime L r)
    have hSr : MeasurableSet (S r) := (hS r).1
    exact (hSr.diff (hNull N hn)).union (hNull _ hUN)
  have hReg' : ∀ s t : NNReal, ∀ D : Set Omega, @MeasurableSet Omega (G s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ {w | s+t < T w} ∩ {w | Y (s+t) w - Y s w ∈ B}) =
          P (D ∩ {w | s < T w}) * P ({w | t < T w} ∩ Y t ⁻¹' B) := by
    intro s t D hD B hB
    have ha := measure_congr (((ae_eq_refl D).inter (heq (s+t))).inter (ae_eq_refl {w | Y (s+t) w - Y s w ∈ B}))
    have hb := measure_congr ((ae_eq_refl D).inter (heq s))
    have hd := measure_congr ((heq t).inter (ae_eq_refl (Y t ⁻¹' B)))
    rw [← ha,← hb,← hd]
    exact hReg s t D hD B hB
  have h0 := Kyprianou.Ch06.WorkerC.ladderStartsAtZeroIncludingKilling P F X L hX hLocal hComplete hAdapted hIndependentOfPast
  have hGood (H : NNReal) : ∀ᵐ w ∂P, H < T w →
      Monotone (fun t => (Y (min t H) w).1) ∧ Monotone (fun t => (Y (min t H) w).2) ∧
      ∀ t, ContinuousWithinAt (fun u => Y (min u H) w) (Ici t) t := by
    filter_upwards [heq H,hX.2.2.2.2] with w he hw
    intro h
    have hfin : inverseLocalTime L H w ≠ ⊤ := by
      change (inverseLocalTime L H w ≠ ⊤) = (H < T w) at he
      exact he.mpr h
    obtain ⟨hm1,hm2,hc⟩ := Kyprianou.Ch06.WorkerC.boundedLadderPathCadlag X L w H hfin hw
    exact ⟨hm1,hm2,fun t => (hc t).1⟩
  obtain ⟨Q,hQ,hSub,hLife,hInd,hFD,hJoint⟩ :=
    Kyprianou.Ch06.WorkerC.genuineKilledLawFromRegeneration P G hG hGm T hTm hT0 hPos Y hY hS' hReg' h0 hGood
  letI := hQ
  refine ⟨q,hq,hrate,Q,hQ,hSub,?_,hInd,?_,?_⟩
  · intro r
    have h := congrArg (fun mu : Measure NNReal => mu (Ioi r)) hLife
    rw [Measure.map_apply measurable_snd measurableSet_Ioi,
      Measure.map_apply hTm measurableSet_Ioi] at h
    exact h.trans (hTail r)
  · intro k times A hA
    rw [← hFD k times A hA]
    apply measure_congr
    filter_upwards [hTe] with w hw
    change (∀ i : Fin k, (if (times i : WithTop NNReal) < total w then
      (↑(Y (times i) w).1,↑(Y (times i) w).2) else (⊤,⊤)) ∈ A i) =
      (∀ i : Fin k, (if times i < T w then
      (↑(Y (times i) w).1,↑(Y (times i) w).2) else (⊤,⊤)) ∈ A i)
    simp only [← hw,WithTop.coe_lt_coe]
  · let lift : NNReal × (NNReal → WithTop NNReal × WithTop NNReal) →
      WithTop NNReal × (NNReal → WithTop NNReal × WithTop NNReal) :=
        fun z => (↑z.1,z.2)
    have hlift : Measurable lift := (WithTop.measurable_coe.comp measurable_fst).prodMk measurable_snd
    have hm := congrArg (Measure.map lift) hJoint
    have hYm (t : NNReal) : Measurable (Y t) := (hY t).mono (hGm t) le_rfl
    let e (x : NNReal × NNReal) : WithTop NNReal × WithTop NNReal := (↑x.1,↑x.2)
    have hem : Measurable e := (WithTop.measurable_coe.comp measurable_fst).prodMk
      (WithTop.measurable_coe.comp measurable_snd)
    have hm1 : Measurable (fun w => (T w,fun t : NNReal =>
        if t < T w then e (Y t w) else (⊤,⊤))) :=
      hTm.prodMk (measurable_pi_lambda _ fun t =>
        (hem.comp (hYm t)).ite (measurableSet_lt measurable_const hTm) measurable_const)
    have hm2 : Measurable (fun (z : {p : NNReal → NNReal × NNReal //
      p 0 = (0, 0) ∧ Monotone (fun t : NNReal => (p t).1) ∧
      Monotone (fun t : NNReal => (p t).2) ∧
      ∀ t : NNReal, ContinuousWithinAt p (Set.Ici t) t ∧
        (t = 0 ∨ ∃ x : NNReal × NNReal, Tendsto p (nhdsWithin t (Set.Iio t)) (nhds x))} × NNReal) => (z.2,fun t : NNReal =>
        if t < z.2 then e (z.1.1 t) else (⊤,⊤))) :=
      measurable_snd.prodMk (measurable_pi_lambda _ fun t =>
        (hem.comp ((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_fst))).ite
          (measurableSet_lt measurable_const measurable_snd) measurable_const)
    rw [Measure.map_map hlift hm1,Measure.map_map hlift hm2] at hm
    refine (Measure.map_congr ?_).trans hm
    filter_upwards [hTe] with w hw
    change (total w,fun t : NNReal => if (t : WithTop NNReal) < total w then e (Y t w) else (⊤,⊤)) =
      ((T w : WithTop NNReal),fun t : NNReal => if t < T w then e (Y t w) else (⊤,⊤))
    simp only [← hw,WithTop.coe_lt_coe]

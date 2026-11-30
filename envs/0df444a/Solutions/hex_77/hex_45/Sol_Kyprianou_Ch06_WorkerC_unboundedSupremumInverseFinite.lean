-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.unboundedSupremumInverseFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:09:40.603845+00:00
-- url     : https://prove2.me/submissions/12a592d9-dd38-4b81-8a02-2b49ed5b2bb8

import Theorems.hex_0c.hex_92.Thm_Kyprianou_Ch06_WorkerC_unboundedStrictRecordStops
import Theorems.hex_10.hex_6d.Thm_Kyprianou_Ch06_WorkerC_positiveRecordClockIncrement
import Theorems.hex_18.hex_ae.Thm_Kyprianou_Ch06_Bridges_stoppedClockBoundInformationAtStopV2
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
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
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    let bounded : Set Omega :=
      {omega | BddAbove (Set.range (fun t : NNReal => X t omega))}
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
    P bounded = 0 →
      (∀ᵐ omega ∂P, ∀ t : NNReal, inverseLocalTime L t omega ≠ ⊤) := by
  classical
  dsimp only
  intro hUn
  let T : Nat → Omega → WithTop NNReal := fun n w =>
    firstEntranceTime X 0 (Ioi (n : Real)) w
  obtain ⟨hstop,hcontacts,hdiv⟩ :=
    Kyprianou.Ch06.WorkerC.unboundedStrictRecordStops P F X hX
      ⟨hLocal.1,hLocal.2.1⟩ hComplete hAdapted hUn
  have hcontact : ∀ᵐ w ∂P, ∃ t : NNReal, 0 < t ∧ t ∈ MaximumContactTimes X w := by
    filter_upwards [hcontacts,hdiv] with w hc hv
    obtain ⟨n,hn⟩ := hv 1
    exact ⟨(T n w).untopD 0,zero_lt_one.trans_le (hn n le_rfl),(hc n).2⟩
  obtain ⟨u,d,hd,hp⟩ :=
    Kyprianou.Ch06.WorkerC.positiveRecordClockIncrement P F X L hLocal hcontact
  letI : P.IsComplete := ⟨fun A hA => hLocal.1.2 0 A (hComplete 0 A hA)⟩
  have hL (t : NNReal) : Measurable (L t) :=
    (hLocal.2.2.1 t).mono (hLocal.1.2 t) le_rfl
  let R (n : Nat) (w : Omega) := (T n w).untopD 0
  have hTm (n : Nat) : Measurable (T n) := by
    apply measurable_of_Iic
    intro t
    cases t using WithTop.recTopCoe with
    | top => simp
    | coe t => exact hLocal.1.2 t _ (hstop n t)
  have hRm (n : Nat) : Measurable (R n) := (WithTop.measurable_untopD 0).comp (hTm n)
  have hEval (g : Omega → NNReal) (hg : Measurable g) :
      Measurable (fun w => L (g w) w) := by
    have ha := Kyprianou.Ch01.aemeasurableRightContinuousRealRandomTimeEvaluation P
      (fun t w => (L t w : Real))
      (fun t => (show Measurable (fun x : NNReal => (x : Real)) from by fun_prop).comp (hL t))
      (by
        filter_upwards [hLocal.2.2.2.1] with w hw
        intro t
        exact NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hw.1 t))
      g hg
    have hm := (aemeasurable_iff_measurable (μ := P)).mp ha
    simpa only [Function.comp_def,Real.toNNReal_coe] using
      (show Measurable Real.toNNReal from by fun_prop).comp hm
  have hGood : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧
      ∀ t, ContinuousWithinAt (fun v => L v w) (Ici t) t := by
    filter_upwards [hLocal.2.2.2.1] with w hw
    exact ⟨hw.2.1,hw.1⟩
  have hzero (K : NNReal) : P {w | ∀ t : NNReal, L t w ≤ K} = 0 := by
    let C : Set Omega := {w | ∀ t : NNReal, L t w ≤ K}
    let A (n : Nat) : Set Omega := {w | T n w ≠ ⊤ ∧ L (R n w) w ≤ K ∧
      d < L (R n w+u) w - L (R n w) w}
    have hAm (n : Nat) : MeasurableSet (A n) := by
      exact (measurableSet_eq_fun (hTm n) measurable_const).compl.inter
        ((measurableSet_le (hEval (R n) (hRm n)) measurable_const).inter
          (measurableSet_lt (show Measurable (fun _ : Omega => (d : Real)) from measurable_const)
            ((show Measurable (fun x : NNReal => (x : Real)) from by fun_prop).comp
              ((hEval (fun w => R n w+u) ((hRm n).add measurable_const)).sub
                (hEval (R n) (hRm n))))))
    let p : ENNReal := P {w | d < L u w-L 0 w}
    have hAlow (n : Nat) : P C * p ≤ P (A n) := by
      let D : Set Omega := {w | L (R n w) w ≤ K}
      let B : Set (NNReal → Real × Real × NNReal) := {f | d < (f u).2.2}
      have hD : @MeasurableSet Omega (InformationAtStop F (T n)) D :=
        Kyprianou.Ch06.Bridges.stoppedClockBoundInformationAtStopV2 P F L (T n)
          hLocal.1 (hstop n) hLocal.2.2.1 hComplete hGood K
      have hB : MeasurableSet B :=
        measurableSet_lt measurable_const ((measurable_pi_apply u).snd.snd)
      have hbad : P {w | T n w ≠ ⊤ ∧ X (R n w) w ≠
          runningMaximum X (R n w) w} = 0 := by
        rw [← measure_empty (μ := P)]
        apply measure_congr
        filter_upwards [hcontacts] with w hw
        apply propext
        change (T n w ≠ ⊤ ∧ X (R n w) w ≠ runningMaximum X (R n w) w) ↔ False
        exact iff_false_intro (fun h => h.2 (hw n).2)
      have hreg := hLocal.2.2.2.2.2.1 (T n) (hstop n) hbad D hD B hB
      have hAeq : {w | T n w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X L (T n) w ∈ B}
          = A n := by
        ext w
        by_cases hf : T n w = ⊤ <;> simp [A,D,B,ShiftedLocalTimeTriple,R,hf]
      rw [hAeq] at hreg
      have horig : P {w | OriginalLocalTimeTriple X L w ∈ B} = p := by
        rfl
      rw [horig] at hreg
      have hle : P C ≤ P {w | T n w ≠ ⊤ ∧ w ∈ D} := by
        apply measure_mono_ae
        filter_upwards [hcontacts] with w hw
        intro hc
        exact ⟨(hw n).1,hc (R n w)⟩
      rw [hreg]
      exact mul_le_mul' hle le_rfl
    have hTail : ∀ᵐ w ∂P, ∃ n : Nat, ∀ m : Nat, n ≤ m → w ∉ A m := by
      filter_upwards [hdiv,hGood] with w hv hw
      by_cases hK : ∃ t : NNReal, K < L t w
      · obtain ⟨t,ht⟩ := hK
        obtain ⟨n,hn⟩ := hv t
        exact ⟨n,fun m hm ha => (not_le_of_gt (ht.trans_le (hw.1 (hn m hm)))) ha.2.1⟩
      · push_neg at hK
        let b : Real := sSup (Set.range (fun t : NNReal => (L t w : Real)))
        have hb : BddAbove (Set.range (fun t : NNReal => (L t w : Real))) :=
          ⟨(K : Real),by rintro _ ⟨t,rfl⟩; exact_mod_cast hK t⟩
        have hle (t : NNReal) : (L t w : Real) ≤ b := le_csSup hb ⟨t,rfl⟩
        have ht : ∃ t : NNReal, b - (d : Real) < (L t w : Real) := by
          by_contra! h
          have hsup : b ≤ b - (d : Real) := by
            apply csSup_le (Set.range_nonempty _)
            rintro _ ⟨t,rfl⟩
            exact h t
          have hd' : (0 : Real) < (d : Real) := by exact_mod_cast hd
          linarith
        obtain ⟨t,ht⟩ := ht
        obtain ⟨n,hn⟩ := hv t
        refine ⟨n,?_⟩
        intro m hm ha
        have hinc : d + L (R m w) w < L (R m w+u) w :=
          lt_tsub_iff_right.mp ha.2.2
        have hinc' : (d : Real) + (L (R m w) w : Real) < (L (R m w+u) w : Real) := by
          exact_mod_cast hinc
        have hmon : (L t w : Real) ≤ (L (R m w) w : Real) := by
          exact_mod_cast hw.1 (hn m hm)
        linarith [hle (R m w+u)]
    let G (n : Nat) : Set Omega := ⋃ m : Nat, ⋃ (_ : n ≤ m), A m
    have hGm (n : Nat) : MeasurableSet (G n) :=
      MeasurableSet.iUnion (fun m => MeasurableSet.iUnion (fun _ => hAm m))
    have hGa : Antitone G := by
      intro i j hij w hw
      simp only [G,Set.mem_iUnion] at hw ⊢
      obtain ⟨m,hm,ha⟩ := hw
      exact ⟨m,hij.trans hm,ha⟩
    have hGzero : P (⋂ n : Nat, G n) = 0 := by
      have he : ∀ᵐ w ∂P, w ∉ ⋂ n : Nat, G n := by
        filter_upwards [hTail] with w hw
        obtain ⟨n,hn⟩ := hw
        intro hi
        have hg := Set.mem_iInter.mp hi n
        simp only [G,Set.mem_iUnion] at hg
        obtain ⟨m,hm,ha⟩ := hg
        exact hn m hm ha
      rw [ae_iff] at he
      simpa only [not_not,Set.setOf_mem_eq] using he
    have hmeasure := hGa.measure_iInter (μ := P) (fun n => (hGm n).nullMeasurableSet)
      ⟨0,measure_ne_top P _⟩
    have hlow : P C * p ≤ ⨅ n : Nat, P (G n) := by
      apply le_iInf
      intro n
      refine (hAlow n).trans (measure_mono ?_)
      intro w hw
      exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨le_rfl,hw⟩⟩
    rw [← hmeasure,hGzero] at hlow
    by_contra hn
    exact (not_le_of_gt (ENNReal.mul_pos hn (ne_of_gt hp))) hlow
  have hae : ∀ᵐ w ∂P, ∀ n : Nat, ∃ t : NNReal, (n : NNReal) < L t w := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    simpa only [not_exists,not_lt] using hzero (n : NNReal)
  filter_upwards [hae] with w hw
  intro s
  obtain ⟨n,hn⟩ := exists_nat_gt s
  obtain ⟨t,ht⟩ := hw n
  exact ne_of_lt ((sInf_le (show (t : WithTop NNReal) ∈
    ((fun v : NNReal => (v : WithTop NNReal)) '' {v | s < L v w}) from
      ⟨t,hn.trans ht,rfl⟩)).trans_lt (WithTop.coe_lt_top t))

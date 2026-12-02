-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.meshCrossWeightedTailSandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:35:08.079453+00:00
-- url     : https://prove2.me/submissions/8f3d3238-770d-47cd-9526-4184f7dac067

import Mathlib
import Theorems.hex_5f.hex_65.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshWeightedTailBounds
import Theorems.hex_a0.hex_4d.Thm_Kyprianou_Ch06_WorkerC1_commonRawGreedyMeshRestart
import Theorems.hex_89.hex_e8.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshUnitMeanPotential
import Theorems.hex_29.hex_d4.Thm_Kyprianou_Ch06_WorkerC1_greedyEpochsAreMaximumContacts
import Theorems.hex_1b.hex_1c.Thm_Kyprianou_Ch06_WorkerC1_extendedExponentialDiscountAlgebra
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega), (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧ ∀ i : Fin k,
        X (s + times i) omega - X s omega ∈ A i} =
      P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (d c : Nat → NNReal) (hd : ∀ n, 0 < d n)
    (hc : ∀ n, 0 < c n) (hclim : Tendsto c atTop (nhds 0))
    (T : Nat → Nat → Omega → WithTop NNReal)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hNorm : ∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
      Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal) :
    let D (n i : Nat) (w : Omega) : Real :=
      if T n i w = ⊤ then 0 else Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))
    ∀ n m i,
      (1-(c m : Real)) * (∫ w, (D n i w)^2 ∂P) ≤
        (∫ w, D n i w * ((c m : Real) * ∑' j,
          if T n i w ≤ T m j w then D m j w else 0) ∂P) ∧
      (∫ w, D n i w * ((c m : Real) * ∑' j,
          if T n i w ≤ T m j w then D m j w else 0) ∂P) ≤
        ∫ w, (D n i w)^2 ∂P := by
  let f (s : WithTop NNReal) : Real :=
    if s = ⊤ then 0 else Real.exp (-(((s.untopD 0 : NNReal) : Real)))
  obtain ⟨hf,hfa,hfb,hf0,hftop,hfmul⟩ :=
    WorkerC1.extendedExponentialDiscountAlgebra
  let F' : Filtration NNReal (inferInstance : MeasurableSpace Omega) :=
    ⟨F,hF.1.1,hF.1.2⟩
  obtain ⟨H,hHm,hRawT,hRestart⟩ :=
    WorkerC1.commonRawGreedyMeshRestart P F X hX hF hComplete hAdapted
      hIndependentOfPast d T hT0 hRec
  have hUnit := WorkerC1.greedyMeshUnitMeanPotential P F X hX hF hComplete
    hAdapted hIndependentOfPast d c T hd hc hclim hT0 hRec hStop hNorm
    H hHm hRawT hRestart
  have hContactAll := WorkerC1.greedyEpochsAreMaximumContacts
    P F X hX hF hComplete d T hT0 hRec
  intro D n m i
  let tau := T n i
  have hTau : IsStoppingTime F' tau := hStop n i
  have hTauMeas : Measurable tau :=
    hTau.measurable.mono hTau.measurableSpace_le le_rfl
  have hContact : ∀ᵐ w ∂P, tau w ≠ ⊤ →
      (tau w).untopD 0 ∈ MaximumContactTimes X w :=
    hContactAll.mono fun w hw => hw n i
  have hTi : Measurable (T n i) := hTauMeas
  have hTj (j : Nat) : Measurable (T m j) :=
    (show IsStoppingTime F' (T m j) from hStop m j).measurable.mono
      (show IsStoppingTime F' (T m j) from hStop m j).measurableSpace_le le_rfl
  let p (w : Omega) (s : WithTop NNReal) : Prop := T n i w ≤ s
  have hp (w : Omega) (a b : WithTop NNReal) (hab : a ≤ b) (ha : p w a) :
      p w b := le_trans ha hab
  have hpm (j : Nat) : MeasurableSet {w | p w (T m j w)} :=
    measurableSet_le hTi (hTj j)
  have hstep (j : Nat) (w : Omega) :
      T m j w + (d m : WithTop NNReal) ≤ T m (j+1) w := by
    rw [hRec]
    apply le_sInf
    rintro _ ⟨r,hr,rfl⟩
    exact hr.1.le
  have hBracket : ∀ᵐ w ∂P,
      (∀ j, p w (T m j w) → tau w ≤ T m j w) ∧
      (∀ j, ¬p w (T m j w) → T m j w ≤ tau w) ∧
      (tau w ≠ ⊤ → ∃ j, p w (T m j w)) := by
    filter_upwards with w
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      exact hj
    · intro j hj
      exact (lt_of_not_ge hj).le
    · intro hw
      obtain ⟨t, htau⟩ := WithTop.ne_top_iff_exists.mp hw
      have htau' : tau w = (t : WithTop NNReal) := htau.symm
      have htime (j : Nat) :
          ((j : NNReal) * d m : WithTop NNReal) ≤ T m j w := by
        induction j with
        | zero =>
            rw [hT0 m w]
            simp only [Nat.cast_zero, WithTop.coe_zero, zero_mul]
            exact le_rfl
        | succ j ih =>
            change (((j+1 : Nat) : NNReal) * d m : WithTop NNReal) ≤ T m (j+1) w
            rw [Nat.cast_succ]
            change (((j : NNReal) + 1) * d m : WithTop NNReal) ≤ T m (j+1) w
            rw [add_mul, one_mul]
            calc
              ((j : NNReal) * d m : WithTop NNReal) + (d m : WithTop NNReal) ≤
                  T m j w + (d m : WithTop NNReal) :=
                    add_le_add_left ih (d m : WithTop NNReal)
              _ ≤ T m (j+1) w := hstep j w
      obtain ⟨j,hj⟩ := exists_nat_gt (t / d m)
      have ht : t < (j : NNReal) * d m := (div_lt_iff₀ (hd m)).mp hj
      have hcast : (t : WithTop NNReal) < ((j : NNReal) * d m : WithTop NNReal) := by
        exact_mod_cast ht
      have hlt : tau w < T m j w := by
        rw [htau']
        exact lt_of_lt_of_le hcast (htime j)
      exact ⟨j,hlt.le⟩
  have hE : ∀ s : NNReal, MeasurableSet[F s]
      (Set.univ ∩ {w | tau w ≤ (s : WithTop NNReal)}) := by
    intro s
    simpa only [Set.univ_inter] using hTau s
  have hTail := WorkerC1.greedyMeshWeightedTailBounds
    P F X hX hF hComplete hAdapted hIndependentOfPast d c
    T hd hc hclim hT0 hRec hStop hNorm H hHm hRawT hRestart hUnit m tau hTau hContact
    Set.univ MeasurableSet.univ hE p hp hpm hBracket f hf hfb
  simp only [Measure.restrict_univ] at hTail
  have hRhs : (∫ w, f (tau w) * f (tau w) ∂P) =
      ∫ w, (D n i w)^2 ∂P := by
    apply integral_congr_ae
    filter_upwards with w
    simp [D,f,tau,pow_two]
  constructor
  · rw [← hRhs]
    simpa [D,f,tau,p] using hTail.1
  · rw [← hRhs]
    simpa [D,f,tau,p] using hTail.2

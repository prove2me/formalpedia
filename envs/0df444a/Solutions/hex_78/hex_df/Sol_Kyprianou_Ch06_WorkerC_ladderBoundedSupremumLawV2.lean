-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.ladderBoundedSupremumLawV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:49:16.472412+00:00
-- url     : https://prove2.me/submissions/68ccf42c-2a3a-4812-bdad-cd23d8108dba

import Theorems.hex_10.hex_1e.Thm_Kyprianou_Ch06_WorkerC_boundedSupremumZeroOrFiniteClock
import Theorems.hex_cb.hex_a0.Thm_Kyprianou_Ch06_WorkerC_zeroLevyClockInfiniteLifetime
import Theorems.hex_b7.hex_1f.Thm_Kyprianou_Ch06_WorkerC_finiteInverseLadderSubordinator
import Theorems.hex_52.hex_46.Thm_Kyprianou_Ch06_WorkerC_finiteLifetimeKilledLadderLawV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter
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
    let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0, 0) ∧
      Monotone (fun t : NNReal => (p t).1) ∧
      Monotone (fun t : NNReal => (p t).2) ∧
      ∀ t : NNReal, ContinuousWithinAt p (Set.Ici t) t ∧
        (t = 0 ∨ ∃ x : NNReal × NNReal,
          Tendsto p (nhdsWithin t (Set.Iio t)) (nhds x))}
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
    (P bounded = 1 →
      (P {omega | ∀ t : NNReal, X t omega = 0} = 1 ∧
        (∀ᵐ omega ∂P, totalLocalTime omega = ⊤) ∧
        IsBivariateSubordinator P ladder) ∨
      (∃ q : Real, 0 < q ∧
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
                else (⊤, ⊤))) Q)) := by
  dsimp only
  intro hb
  rcases Kyprianou.Ch06.WorkerC.boundedSupremumZeroOrFiniteClock
    P F X L hX hLocal hComplete hAdapted hIndependentOfPast hb with hz | hf
  · left
    obtain ⟨hfinite,hlife⟩ := Kyprianou.Ch06.WorkerC.zeroLevyClockInfiniteLifetime
      P F X L hX hLocal hComplete hAdapted hIndependentOfPast hz
    have hzero : P {w | ∀ t : NNReal, X t w = 0} = 1 := by
      rw [← measure_univ (μ := P)]
      apply measure_congr
      filter_upwards [hz] with w hw
      change (∀ t : NNReal, X t w = 0) = (w ∈ (Set.univ : Set Omega))
      simp [hw]
    exact ⟨hzero,hlife,Kyprianou.Ch06.WorkerC.finiteInverseLadderSubordinator
      P F X L hX hLocal hComplete hAdapted hIndependentOfPast hfinite⟩
  · exact Or.inr (Kyprianou.Ch06.WorkerC.finiteLifetimeKilledLadderLawV2
      P F X L hX hLocal hComplete hAdapted hIndependentOfPast hf)

-- Prove2me | solution 1 for Kyprianou.Ch06.ascendingLadderTimeDriftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:40:41.742806+00:00
-- url     : https://prove2.me/submissions/5b27b709-fe36-4572-8ea0-e664a2fd12f9

import Theorems.hex_2c.hex_f2.Thm_Kyprianou_Ch06_WorkerC_ladderTimeExponentWithOccupationDrift
import Theorems.hex_9e.hex_50.Thm_Kyprianou_Ch06_WorkerC_ladderTimeInverseStrongSlope
import Theorems.hex_7e.hex_d4.Thm_Kyprianou_Ch06_WorkerC_nnrealKilledExponentSlope
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (a : NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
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
    (hOccupation : ∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real)) :
    let isTimeExponent := fun (kill d : NNReal) (nu : Measure NNReal) =>
      nu {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu) < ⊤ ∧
      ∀ s q : NNReal,
        (∫ omega,
          let tau := inverseLocalTime L s omega
          if tau = ⊤ then (0 : Real) else
            Real.exp (-(q : Real) * (↑(tau.untopD 0) : Real)) ∂P) =
          Real.exp (-(s : Real) * ((kill : Real) +
            (d : Real) * (q : Real) +
            (∫⁻ y : NNReal, ENNReal.ofReal
              (1 - Real.exp (-(q : Real) * (y : Real))) ∂nu).toReal))
    (∃ (kill : NNReal) (nu : Measure NNReal), isTimeExponent kill a nu) ∧
    (∀ (kill d : NNReal) (nu : Measure NNReal),
      isTimeExponent kill d nu → d = a) ∧
    (∀ᵐ omega ∂P, (∃ delta : NNReal, 0 < delta ∧
      ∀ s : NNReal, s < delta → inverseLocalTime L s omega ≠ ⊤) ∧
      Tendsto (fun t : NNReal =>
        (inverseLocalTime L t omega).untopD 0 / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds a)) := by
  dsimp only
  obtain ⟨k₀, ν₀, h₀⟩ := Kyprianou.Ch06.WorkerC.ladderTimeExponentWithOccupationDrift
    P F X L a hX hL hComplete hAdapted hIndependentOfPast hOccupation
  refine ⟨⟨k₀, ν₀, h₀⟩, ?_, ?_⟩
  · intro k d ν h
    have heq : ∀ q : NNReal, (k : ℝ) + (d : ℝ) * (q : ℝ) +
        (∫⁻ y : NNReal, ENNReal.ofReal
          (1 - Real.exp (-(q : ℝ) * (y : ℝ))) ∂ν).toReal =
        (k₀ : ℝ) + (a : ℝ) * (q : ℝ) +
        (∫⁻ y : NNReal, ENNReal.ofReal
          (1 - Real.exp (-(q : ℝ) * (y : ℝ))) ∂ν₀).toReal := by
      intro q
      have hex := (h.2.2 1 q).symm.trans (h₀.2.2 1 q)
      have he := Real.exp_injective hex
      simp only [NNReal.coe_one, neg_one_mul, neg_inj] at he
      exact he
    have hd := Kyprianou.Ch06.WorkerC.nnrealKilledExponentSlope k d ν h.2.1
    have ha := Kyprianou.Ch06.WorkerC.nnrealKilledExponentSlope k₀ a ν₀ h₀.2.1
    have hh := hd.congr' (show ∀ᶠ q : ℝ in atTop,
        ((k : ℝ) + (d : ℝ) * q +
          (∫⁻ y : NNReal, ENNReal.ofReal (1 - Real.exp (-q * (y : ℝ))) ∂ν).toReal) / q =
        ((k₀ : ℝ) + (a : ℝ) * q +
          (∫⁻ y : NNReal, ENNReal.ofReal (1 - Real.exp (-q * (y : ℝ))) ∂ν₀).toReal) / q from by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
      simpa only [Real.coe_toNNReal q hq] using
        congrArg (fun z : ℝ => z / q) (heq q.toNNReal))
    exact_mod_cast tendsto_nhds_unique hh ha
  · exact Kyprianou.Ch06.WorkerC.ladderTimeInverseStrongSlope
      P F X L a hX hL hComplete hAdapted hIndependentOfPast hOccupation

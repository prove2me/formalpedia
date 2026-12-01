-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockContactV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T21:33:36.937165+00:00
-- url     : https://prove2.me/submissions/10816661-b511-40f9-b6b3-d607ef6d53e0

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_a4.hex_c2.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockContactRegularV2
import Theorems.hex_ba.hex_ff.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockContactMarkedV2
import Theorems.hex_6a.hex_cf.Thm_Kyprianou_Ch06_Bridges_closedPositiveEntranceRegularOrIrregularV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (s : NNReal) :
    P {w | excursionInverseClockV2 L s w ≠ ⊤ ∧ X ((excursionInverseClockV2 L s w).untopD 0) w ≠ runningMaximum X ((excursionInverseClockV2 L s w).untopD 0) w} = 0 := by
  have hMeasQ : ∀ t : NNReal, @Measurable (NullMeasurableSpace Omega P) Real NullMeasurableSpace.instMeasurableSpace Real.measurableSpace (X t) := by
    intro t
    obtain ⟨hMeas, _, _, _, _⟩ := hX
    exact (hMeas t).nullMeasurable
  have hXQ : @IsRealLevyProcess (NullMeasurableSpace Omega P) NullMeasurableSpace.instMeasurableSpace P.completion X := by
    obtain ⟨hMeas, h0, hStat, hIndep, hCadlag⟩ := hX
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t
      exact (hMeas t).nullMeasurable
    · exact h0
    · intro a b
      have h1 : Measure.map (fun (ω : NullMeasurableSpace Omega P) => X (a + b) ω - X a ω) P.completion =
          Measure.map (fun ω => X (a + b) ω - X a ω) P := by
        apply Measure.ext
        intro t ht
        have hfQ : @Measurable (NullMeasurableSpace Omega P) Real NullMeasurableSpace.instMeasurableSpace Real.measurableSpace (fun (ω : NullMeasurableSpace Omega P) => X (a + b) ω - X a ω) :=
          (hMeasQ (a + b)).sub (hMeasQ a)
        have hfP : Measurable (fun ω => X (a + b) ω - X a ω) :=
          (hMeas (a + b)).sub (hMeas a)
        calc Measure.map (fun (ω : NullMeasurableSpace Omega P) => X (a + b) ω - X a ω) P.completion t
            = P.completion ((fun (ω : NullMeasurableSpace Omega P) => X (a + b) ω - X a ω) ⁻¹' t) :=
              Measure.map_apply hfQ ht
          _ = P ((fun ω => X (a + b) ω - X a ω) ⁻¹' t) :=
              MeasureTheory.Measure.completion_apply P _
          _ = Measure.map (fun ω => X (a + b) ω - X a ω) P t :=
              (Measure.map_apply hfP ht).symm
      have h2 : Measure.map (fun (ω : NullMeasurableSpace Omega P) => X b ω) P.completion =
          Measure.map (X b) P := by
        apply Measure.ext
        intro t ht
        calc Measure.map (fun (ω : NullMeasurableSpace Omega P) => X b ω) P.completion t
            = P.completion ((fun (ω : NullMeasurableSpace Omega P) => X b ω) ⁻¹' t) :=
              Measure.map_apply (hMeasQ b) ht
          _ = P ((X b) ⁻¹' t) :=
              MeasureTheory.Measure.completion_apply P _
          _ = Measure.map (X b) P t :=
              (Measure.map_apply (hMeas b) ht).symm
      calc Measure.map (fun (ω : NullMeasurableSpace Omega P) => X (a + b) ω - X a ω) P.completion
          = Measure.map (fun ω => X (a + b) ω - X a ω) P := h1
        _ = Measure.map (X b) P := hStat a b
        _ = Measure.map (fun (ω : NullMeasurableSpace Omega P) => X b ω) P.completion := h2.symm
    · intro n times hMono A hMeasA
      have hLHS : P.completion {ω | ∀ i : Fin n, X (times i.succ) ω - X (times i.castSucc) ω ∈ A i} =
          P {ω | ∀ i : Fin n, X (times i.succ) ω - X (times i.castSucc) ω ∈ A i} :=
        MeasureTheory.Measure.completion_apply P _
      have hRHS : ∀ i : Fin n, P.completion {ω | X (times i.succ) ω - X (times i.castSucc) ω ∈ A i} =
          P {ω | X (times i.succ) ω - X (times i.castSucc) ω ∈ A i} := by
        intro i
        exact MeasureTheory.Measure.completion_apply P _
      calc P.completion {ω | ∀ i : Fin n, X (times i.succ) ω - X (times i.castSucc) ω ∈ A i}
          = P {ω | ∀ i : Fin n, X (times i.succ) ω - X (times i.castSucc) ω ∈ A i} := hLHS
        _ = ∏ i : Fin n, P {ω | X (times i.succ) ω - X (times i.castSucc) ω ∈ A i} :=
            hIndep n times hMono A hMeasA
        _ = ∏ i : Fin n, P.completion {ω | X (times i.succ) ω - X (times i.castSucc) ω ∈ A i} :=
            Finset.prod_congr rfl (fun i _ => (hRHS i).symm)
    · exact hCadlag
  haveI : IsProbabilityMeasure P.completion :=
    ⟨by
      calc P.completion (Set.univ) = P (Set.univ) :=
        MeasureTheory.Measure.completion_apply P _
        _ = 1 := measure_univ⟩
  have hDichQ := Kyprianou.Ch06.Bridges.closedPositiveEntranceRegularOrIrregularV2 P.completion X hXQ
  rcases hDichQ with hRegQ | hIrregQ
  · have hRegP : IsRegularFor P X 0 (Set.Ici (0 : Real)) := by
      unfold IsRegularFor at *
      have hEq : P.completion {w | firstEntranceTime X 0 (Set.Ici 0) w = 0} =
          P {w | firstEntranceTime X 0 (Set.Ici 0) w = 0} :=
        MeasureTheory.Measure.completion_apply P _
      calc P {w | firstEntranceTime X 0 (Set.Ici 0) w = 0}
          = P.completion {w | firstEntranceTime X 0 (Set.Ici 0) w = 0} := hEq.symm
        _ = 1 := hRegQ
    exact Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockContactRegularV2 P X F L hX hLocal hRegP s
  · have hIrregP : IsIrregularFor P X 0 (Set.Ici (0 : Real)) := by
      unfold IsIrregularFor at *
      have hEq : P.completion {w | firstEntranceTime X 0 (Set.Ici 0) w = 0} =
          P {w | firstEntranceTime X 0 (Set.Ici 0) w = 0} :=
        MeasureTheory.Measure.completion_apply P _
      calc P {w | firstEntranceTime X 0 (Set.Ici 0) w = 0}
          = P.completion {w | firstEntranceTime X 0 (Set.Ici 0) w = 0} := hEq.symm
        _ = 0 := hIrregQ
    exact Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockContactMarkedV2 P X F L hX hLocal hIrregP s

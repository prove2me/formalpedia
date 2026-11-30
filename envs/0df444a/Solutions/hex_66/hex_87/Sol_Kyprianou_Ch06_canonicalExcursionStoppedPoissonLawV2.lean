-- Prove2me | solution 1 for Kyprianou.Ch06.canonicalExcursionStoppedPoissonLawV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:56:44.603357+00:00
-- url     : https://prove2.me/submissions/c4b047b8-3e15-481c-bb94-88f6e8c8c64b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_07.hex_6e.Thm_Kyprianou_Ch06_Bridges_zeroProcessCanonicalExcursionLawV2
import Theorems.hex_3f.hex_a9.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionLifetimeExponentialLawV2
import Theorems.hex_ff.hex_7d.Thm_Kyprianou_Ch06_canonicalExcursionConfigurationAEMeasurableV2
import Theorems.hex_aa.hex_23.Thm_Kyprianou_Ch06_canonicalTerminalExcursionInfiniteV2
import Theorems.hex_21.hex_b4.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionConfigurationCountableV2
import Theorems.hex_dc.hex_55.Thm_Kyprianou_Ch06_Bridges_finiteLongExcursionMarksBeforeSurvivingLabelV2
import Theorems.hex_e7.hex_99.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionStrictTailRegenerationV2
import Theorems.hex_bb.hex_66.Thm_Kyprianou_Ch06_Bridges_stoppedRegenerativeExcursionMeasureCharacterisationV2
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Reduce the canonical excursion law to its probabilistic regeneration
and the abstract regenerative marked-measure characterisation. -/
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
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    let E := ExcursionMarkV2
    let config := preterminalExcursionConfigurationV2 X L
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let Einf : Set E := {z | excursionLifetimeV2 z = ⊤}
    let Marked := NNReal × E
    let State := Measure Marked × WithTop NNReal × Option E × Measure Marked
    let actual : Omega → WithTop NNReal × Option E × Measure Marked :=
      fun omega => (life omega, term omega, config omega)
    ∃ n : Measure E, SigmaFinite n ∧ MeasurableSet Einf ∧
      n Einf < ⊤ ∧
      (∀ t : NNReal,
        P {omega | (t : WithTop NNReal) < life omega} =
          ENNReal.ofReal (Real.exp (-((n Einf).toReal) * (t : Real)))) ∧
      (P {omega | ∀ t : NNReal, X t omega = 0} = 1 →
        n = 0 ∧ ∀ᵐ omega ∂P,
          life omega = ⊤ ∧ term omega = none ∧ config omega = 0) ∧
      (P {omega | ¬ BddAbove (Set.range (fun t : NNReal => X t omega))} = 1 →
        n Einf = 0 ∧
        ∃ N : Omega → Measure Marked,
          (∀ᵐ omega ∂P, N omega = config omega) ∧
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
            ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) N) ∧
      (P {omega | BddAbove (Set.range (fun t : NNReal => X t omega))} = 1 →
        (P {omega | ∀ t : NNReal, X t omega = 0} ≠ 1 → 0 < n Einf) ∧
        ∃ (Q : Measure State) (hQ : IsProbabilityMeasure Q),
          letI : IsProbabilityMeasure Q := hQ
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 Q
            ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) (fun z => z.1) ∧
          (∀ᵐ z ∂Q, ∃ A : Set Marked,
            A.Countable ∧
            (∀ a ∈ A, 0 < a.1) ∧
            (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
            z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
            z.2.2.2 = z.1.restrict
              {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
            (if z.2.1 = ⊤ then
              z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
            else
              ∃ m : E, z.2.2.1 = some m ∧
                (z.2.1.untopD 0, m) ∈ A ∧ excursionLifetimeV2 m = ⊤ ∧
                ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ →
                  z.2.1 ≤ (a.1 : WithTop NNReal))) ∧
          Measure.map actual P = Measure.map (fun z : State => z.2) Q) := by
  classical
  by_cases hZero : P {w | ∀ t : NNReal, X t w = 0} = 1
  · exact Bridges.zeroProcessCanonicalExcursionLawV2 P X F L hX hLocal hComplete
      hAdapted hIndependentOfPast hZero
  dsimp only
  letI : P.IsComplete := Measure.isComplete_iff.mpr fun A hA =>
    hLocal.1.2 0 A (hComplete 0 A hA)
  have hm := canonicalExcursionConfigurationAEMeasurableV2 P X F L hX hLocal
    hComplete hAdapted hIndependentOfPast
  have hl := aemeasurable_iff_measurable.mp hm.fst
  have ht := aemeasurable_iff_measurable.mp hm.snd.fst
  have hc := aemeasurable_iff_measurable.mp hm.snd.snd
  obtain ⟨q,hq,hsurv,hunbounded,hbounded⟩ :=
    Bridges.canonicalExcursionLifetimeExponentialLawV2 P X F L hX hLocal hComplete
      hAdapted hIndependentOfPast
  have hterminal : ∀ᵐ w ∂P, if totalLocalTimeV2 L w = ⊤ then
      terminalExcursionV2 X L w = none else
        ∃ m : ExcursionMarkV2, terminalExcursionV2 X L w = some m ∧
          excursionLifetimeV2 m = ⊤ := by
    filter_upwards [canonicalTerminalExcursionInfiniteV2 P X F L hX hLocal
      hComplete hAdapted hIndependentOfPast] with w hw
    split
    · rename_i he
      simp [terminalExcursionV2,he]
    · rename_i he
      exact hw he
  have hpoints : ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
      A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧
        (a.1 : WithTop NNReal) < totalLocalTimeV2 L w ∧
        excursionLifetimeV2 a.2 ≠ ⊤) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      preterminalExcursionConfigurationV2 X L w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (∀ H δ : NNReal, (H : WithTop NNReal) < totalLocalTimeV2 L w → 0 < δ →
        {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite) := by
    filter_upwards [] with w
    let A : Set (NNReal × ExcursionMarkV2) := {a | 0 < a.1 ∧
      (a.1 : WithTop NNReal) < totalLocalTimeV2 L w ∧
      indexedExcursionV2 X L a.1 w = some a.2}
    refine ⟨A,Bridges.preterminalExcursionConfigurationCountableV2 X L w,?_,?_,rfl,?_⟩
    · intro a ha
      refine ⟨ha.1,ha.2.1,?_⟩
      have hex : ∃ t : NNReal, a.1 < L t w := by
        by_contra hn
        apply not_le_of_gt ha.2.1
        apply iSup_le
        intro t
        exact WithTop.coe_le_coe.mpr (le_of_not_gt fun hh => hn ⟨t,hh⟩)
      obtain ⟨T,hT⟩ := hex
      have hb : excursionInverseClockV2 L a.1 w ≠ ⊤ :=
        ne_of_lt ((sInf_le (show (T : WithTop NNReal) ∈
          ((fun t : NNReal => (t : WithTop NNReal)) '' {t | a.1 < L t w}) from
            ⟨T,hT,rfl⟩)).trans_lt (WithTop.coe_lt_top T))
      have hz := ha.2.2
      unfold indexedExcursionV2 at hz
      rcases hd : indexedExcursionDataV2 X L a.1 w with _ | data
      · simp [hd] at hz
      · simp only [hd,Option.bind_some] at hz
        split at hz
        next hv =>
          have he : data = a.2.val := congrArg Subtype.val (Option.some.inj hz)
          unfold indexedExcursionDataV2 at hd
          dsimp only at hd
          split at hd
          next hab =>
            have hdata := Option.some.inj hd
            unfold excursionLifetimeV2
            rw [← he,← hdata]
            exact WithTop.coe_ne_top
          next => contradiction
        next => contradiction
    · intro a ha b hb he
      apply Prod.ext he
      exact Option.some.inj (ha.2.2.symm.trans (by rw [he]; exact hb.2.2))
    · intro H δ hH hδ
      apply (Bridges.finiteLongExcursionMarksBeforeSurvivingLabelV2 X L w H δ hH hδ).subset
      intro a ha
      exact ⟨ha.1.1,ha.2.1,ha.1.2.2,ha.2.2⟩
  have hreg := Bridges.canonicalExcursionStrictTailRegenerationV2 P X F L hX hLocal
    hComplete hAdapted hIndependentOfPast
  obtain ⟨n,hn,hEinf,hRate,hUnkilled,Q,hQ,hPRM,hA,hLaw⟩ :=
    Bridges.stoppedRegenerativeExcursionMeasureCharacterisationV2 P
      (totalLocalTimeV2 L) (terminalExcursionV2 X L) (preterminalExcursionConfigurationV2 X L)
      hl ht hc q hq hsurv hpoints hterminal hreg
  refine ⟨n,hn,hEinf,?_,?_,?_,?_,?_⟩
  · rw [hRate]
    exact ENNReal.ofReal_lt_top
  · intro t
    rw [hRate,ENNReal.toReal_ofReal hq]
    exact hsurv t
  · intro h
    exact (hZero h).elim
  · intro hu
    have hq0 := hunbounded hu
    refine ⟨?_,hUnkilled hq0⟩
    rw [hRate,hq0,ENNReal.ofReal_zero]
  · intro hb
    refine ⟨?_,Q,hQ,hPRM,hA,hLaw⟩
    intro hz
    rw [hRate]
    exact ENNReal.ofReal_pos.mpr (hbounded hb hz)

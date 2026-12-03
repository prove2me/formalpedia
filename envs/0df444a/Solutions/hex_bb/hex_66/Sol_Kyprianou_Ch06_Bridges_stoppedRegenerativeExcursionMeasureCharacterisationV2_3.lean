-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.stoppedRegenerativeExcursionMeasureCharacterisationV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T07:25:03.487313+00:00
-- url     : https://prove2.me/submissions/5c97468b-0042-44cc-bebc-a622129ff691
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_da.hex_a2.Thm_zeroKillingPRMFromLinkedCouplingAndPointsV8
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_4f.hex_4c.Def_SimpleExcursionConfiguration
import Mathlib.Probability.Independence.Basic
import Theorems.hex_67.hex_18.Thm_linkedStoppedExcursionIntensityAndCouplingV8
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal) (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hTerm : Measurable term) (hConfig : Measurable config)
    (q : Real) (hq : 0 ≤ q)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} =
      ENNReal.ofReal (Real.exp (-q*(s : Real))))
    (hPoints : ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
      A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧ (a.1 : WithTop NNReal) < life w ∧
        excursionLifetimeV2 a.2 ≠ ⊤) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (∀ H δ : NNReal, (H : WithTop NNReal) < life w → 0 < δ →
        {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite))
    (hTerminal : ∀ᵐ w ∂P, if life w = ⊤ then term w = none else
      ∃ m : ExcursionMarkV2, term w = some m ∧ excursionLifetimeV2 m = ⊤)
    (hReg :
      let actual : Omega → WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      fun w => (life w, term w, config w)
    let prior (s : NNReal) (w : Omega) :=
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let tail (s : NNReal) (w : Omega) :
        WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else ((life w).untopD 0-s : NNReal),
        term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a => (a.1-s,a.2)))
    ∀ (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2)))
      (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))),
      MeasurableSet A → MeasurableSet B →
      P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A ∧ tail s w ∈ B} =
        P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A} *
          P {w | actual w ∈ B}) :
    let E := ExcursionMarkV2
    let Einf : Set E := {z | excursionLifetimeV2 z = ⊤}
    let Marked := NNReal × E
    let State := Measure Marked × WithTop NNReal × Option E × Measure Marked
    let actual : Omega → WithTop NNReal × Option E × Measure Marked :=
      fun w => (life w, term w, config w)
    ∃ n : Measure E, SigmaFinite n ∧ MeasurableSet Einf ∧
      n Einf = ENNReal.ofReal q ∧
      (q = 0 → ∃ N : Omega → Measure Marked,
          (∀ᵐ w ∂P, N w = config w) ∧
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
            ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) N) ∧
      ∃ (Q : Measure State) (hQ : IsProbabilityMeasure Q),
        letI : IsProbabilityMeasure Q := hQ
        Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 Q
          ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) (fun z => z.1) ∧
        (∀ᵐ z ∂Q, ∃ A : Set Marked,
          A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
          (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
          z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
          z.2.2.2 = z.1.restrict {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
          (if z.2.1 = ⊤ then z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
           else ∃ m : E, z.2.2.1 = some m ∧ (z.2.1.untopD 0,m) ∈ A ∧
             excursionLifetimeV2 m = ⊤ ∧
             ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ → z.2.1 ≤ (a.1 : WithTop NNReal))) ∧
        Measure.map actual P = Measure.map (fun z : State => z.2) Q := by
  dsimp only
  obtain ⟨n, hn, he, hm, Q, hQ, hp, hc, hl⟩ :=
    linkedStoppedExcursionIntensityAndCouplingV8 P life term config hLife hTerm hConfig q hq
      hSurv hPoints hTerminal hReg
  refine ⟨n, hn, he, hm, ?_, Q, hQ, hp, hc, hl⟩
  intro hzero
  have hr : ∀ᵐ z ∂Q, z.2.2.2 = z.1.restrict
      {a : NNReal × ExcursionMarkV2 | (a.1 : WithTop NNReal) < z.2.1} := by
    filter_upwards [hc] with z hz
    obtain ⟨A,h1,h2,h3,h4,hh,h6⟩ := hz
    exact hh
  exact zeroKillingPRMFromLinkedCouplingAndPointsV8 P life term config hLife hTerm hPoints
    hConfig q hSurv n Q hQ hp hr hl hzero

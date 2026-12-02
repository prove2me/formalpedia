-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.markedFiltrationStratifiedOnlyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T06:47:24.255716+00:00
-- url     : https://prove2.me/submissions/9570ca6f-7237-4d3e-9213-63fe205d2519

-- Marked filtration stratified-only: direct application of Proved efbf.
-- Imports Proved main-graph efbfc09c to avoid stranded. Split file (~50 lines).
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_ef.hex_bf.Thm_Kyprianou_Ch06_WorkerC2_countStratifiedFiltration
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0))
    (lam : Real) (hl : 0 < lam)
    (Nmono : NNReal → Omega → Nat)
    (hNmono : ∀ w, Monotone (fun t => Nmono t w))
    (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt)
    (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
    (marks : Nat → OmegaExt → NNReal)
    (H : NNReal → Nat → MeasurableSpace OmegaExt)
    (hQprob : IsProbabilityMeasure Q) (hQcomp : Q.IsComplete)
    (hHmono : ∀ j, Monotone (fun t => H t j)) (hJmono : ∀ t, Monotone (H t))
    (hHle : ∀ t j, H t j ≤ mExt)
    (hHnull : ∀ t j (A : Set OmegaExt), Q A = 0 → @MeasurableSet OmegaExt (H t j) A)
    (hHN : ∀ t j, @Measurable OmegaExt Nat (H t j) inferInstance (fun z => Nmono t (pi z)))
    (hHM : ∀ t j i, i ≤ j → @Measurable OmegaExt NNReal (H t j) inferInstance (marks i)) :
    ∃ (G : NNReal → MeasurableSpace OmegaExt),
      IsFiltration G ∧
      (∀ t A, Q A = 0 → @MeasurableSet OmegaExt (G t) A) ∧
      (∀ t, H t 0 ≤ G t) ∧
      (∀ t i A, MeasurableSet A → @MeasurableSet OmegaExt (G t) {z | i ≤ (fun t z => Nmono t (pi z)) t z ∧ marks i z ∈ A}) ∧
      (∀ t, @Measurable OmegaExt NNReal (G t) inferInstance (fun z => ∑ i ∈ Finset.range ((fun t z => Nmono t (pi z)) t z + 1), marks i z)) ∧
      (∀ t B, @MeasurableSet OmegaExt (G t) B → ∀ j, @MeasurableSet OmegaExt (H t j) (B ∩ {z | (fun t z => Nmono t (pi z)) t z = j})) := by
  classical
  letI : MeasurableSpace OmegaExt := mExt
  have hNmono' : ∀ w : OmegaExt, Monotone (fun t => (fun t z => Nmono t (pi z)) t w) := by
    intro w t1 t2 hle
    exact hNmono (pi w) hle
  obtain ⟨G, hGfil, hGnull, hGge, hGmask, hGsum, hGstrat⟩ :=
    Kyprianou.Ch06.WorkerC2.countStratifiedFiltration (Omega := OmegaExt)
      Q H (fun t z => Nmono t (pi z)) marks hHmono hJmono hHle hHnull hHN hNmono' hHM
  exact ⟨G, hGfil, hGnull, hGge, hGmask, hGsum, hGstrat⟩

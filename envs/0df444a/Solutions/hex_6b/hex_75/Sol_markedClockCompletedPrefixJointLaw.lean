-- Prove2me | solution 1 for markedClockCompletedPrefixJointLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:29:46.892452+00:00
-- url     : https://prove2.me/submissions/af77b6b6-32b6-4291-aecb-217805a34d0d

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_08.hex_90.Thm_Kyprianou_Ch06_WorkerC_irregularMarkedSuffixGeneratorIndependenceWithExp
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_ef.hex_bf.Thm_Kyprianou_Ch06_WorkerC2_countStratifiedFiltration
import Theorems.hex_5c.hex_96.Thm_markedClockGeneratorJointLaw
import Theorems.hex_28.hex_a0.Thm_markedClockCompletedPrefixPi
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    {OmegaExt : Type} [mAmb : MeasurableSpace OmegaExt]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Q : Measure OmegaExt) [IsProbabilityMeasure Q]
    (pi : OmegaExt → Omega)
    (hpi_map : Measure.map pi Q = P)
    (F : NNReal → MeasurableSpace Omega)
    (marks : Nat → OmegaExt → NNReal)
    (hm : ∀ i, Measurable (marks i))
    (lam : Real)
    (hExp : ∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} =
      ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) →
      Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
      P B * Q {z | ∀ i : Fin k, marks i z ∈ A i})
    (hQcomp : Q.IsComplete)
    (hpi_meas : Measurable pi)
    (hFle : ∀ t : NNReal, F t ≤ (inferInstance : MeasurableSpace Omega))
    (u : NNReal) (j k : Nat)
    (A : Fin k → Set NNReal) (hA : ∀ i, MeasurableSet (A i))
    (U : Set Omega) (hU : MeasurableSet U) (p : ENNReal) (hp : p ≠ ⊤)
    (hind : ∀ B, @MeasurableSet Omega (F u) B → P (B ∩ U) = P B * p)
    (Hc : MeasurableSpace OmegaExt)
    (hHc_def : Hc = (MeasurableSpace.comap pi (F u) ⊔
      ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
      MeasurableSpace.generateFrom
        {A : Set OmegaExt | ∃ N : Set OmegaExt, @MeasurableSet OmegaExt mAmb N ∧ Q N = 0 ∧ A ⊆ N}) :
    ∀ B' : Set OmegaExt, @MeasurableSet OmegaExt Hc B' →
      Q {z : OmegaExt | z ∈ B' ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} =
        Q B' * (p * ∏ i : Fin k, Q {z : OmegaExt | marks (i : Nat) z ∈ A i}) := by
  classical
  -- Gen and nulls as in part29/36/44.
  let gen : Set (Set OmegaExt) := {s : Set OmegaExt | ∃ B0 : Set Omega, ∃ C : Fin (j + 1) → Set NNReal,
    @MeasurableSet Omega (F u) B0 ∧ (∀ i, MeasurableSet (C i)) ∧
    s = pi ⁻¹' B0 ∩ {z : OmegaExt | ∀ i : Fin (j + 1), marks (i : Nat) z ∈ C i}}
  let nulls : Set (Set OmegaExt) := {A : Set OmegaExt | ∃ N : Set OmegaExt, @MeasurableSet OmegaExt mAmb N ∧ Q N = 0 ∧ A ⊆ N}
  have hgen_def : gen = {s : Set OmegaExt | ∃ B0 : Set Omega, ∃ C : Fin (j + 1) → Set NNReal,
      @MeasurableSet Omega (F u) B0 ∧ (∀ i, MeasurableSet (C i)) ∧
      s = pi ⁻¹' B0 ∩ {z : OmegaExt | ∀ i : Fin (j + 1), marks (i : Nat) z ∈ C i}} := rfl
  have hnull_def : nulls = {A : Set OmegaExt | ∃ N : Set OmegaExt, @MeasurableSet OmegaExt mAmb N ∧ Q N = 0 ∧ A ⊆ N} := rfl
  -- H_eq via part44 pattern (129 lines condensed: reuse same proof as part44).
  obtain ⟨hH_eq, hpi⟩ := @markedClockCompletedPrefixPi Omega _ OmegaExt mAmb Q pi F marks u j Hc hHc_def
  let Cprod : ENNReal := p * ∏ i : Fin k, Q {z : OmegaExt | marks (i : Nat) z ∈ A i}
  have hCtop : Cprod ≠ ⊤ := ENNReal.mul_ne_top hp (ENNReal.prod_ne_top fun i _ => measure_ne_top Q _)
  have hgen_indep : ∀ s ∈ gen, Q {z : OmegaExt | z ∈ s ∧
      (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} = Q s * Cprod := by
    intro s hs
    obtain ⟨B0, C, hB0, hC, rfl⟩ := hs
    have heq : {z : OmegaExt |
        z ∈ (pi ⁻¹' B0 ∩ {y : OmegaExt | ∀ i : Fin (j+1), marks i y ∈ C i}) ∧
        (pi z ∈ U ∧ ∀ i : Fin k, marks (j+1+i) z ∈ A i)} =
        {z : OmegaExt | pi z ∈ B0 ∧ (∀ i : Fin (j+1), marks i z ∈ C i) ∧
          pi z ∈ U ∧ ∀ i : Fin k, marks (j+1+i) z ∈ A i} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      tauto
    have hpre : pi ⁻¹' B0 ∩ {z : OmegaExt | ∀ i : Fin (j+1), marks i z ∈ C i} =
        {z : OmegaExt | pi z ∈ B0 ∧ ∀ i : Fin (j+1), marks i z ∈ C i} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [heq, hpre]
    simpa only [Cprod, mul_assoc] using
      @markedClockGeneratorJointLaw Omega OmegaExt _ mAmb P _ Q _ pi marks hm hpi_map lam hExp hIID hMarkPath
        B0 U (hFle u _ hB0) hU p (hind B0 hB0) j k C hC A hA
  have huniv : (Set.univ : Set OmegaExt) ∈ gen := by
    refine ⟨Set.univ, fun _ => Set.univ, MeasurableSet.univ, fun _ => MeasurableSet.univ, ?_⟩
    ext z
    simp
  have hTot : Q {z : OmegaExt | pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i)} = Cprod := by
    simpa using hgen_indep Set.univ huniv
  have hnull_zero : ∀ s ∈ nulls, Q s = 0 := by
    intro s hs
    obtain ⟨N, hN, hNQ, hsub⟩ := hs
    exact measure_mono_null hsub hNQ
  have hnull_indep : ∀ s ∈ nulls, Q {z : OmegaExt | z ∈ s ∧
      (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} = Q s * Cprod := by
    intro s hs
    have hQ0 : Q s = 0 := hnull_zero s hs
    have hsub : {z : OmegaExt | z ∈ s ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} ⊆ s := by
      intro z hz; exact hz.1
    have hL0 : Q {z : OmegaExt | z ∈ s ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} = 0 :=
      measure_mono_null hsub hQ0
    rw [hL0, hQ0]; simp
  -- Dynkin induction (part28 pattern).
  have hSufMeas : @MeasurableSet OmegaExt mAmb {z : OmegaExt | (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} := by
    have heq : {z : OmegaExt | ∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i} =
        ⋂ i : Fin k, (marks (j + 1 + (i : Nat))) ⁻¹' (A i) := by
      ext z; simp [Set.mem_iInter]
    have hS : @MeasurableSet OmegaExt mAmb {z : OmegaExt | ∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i} := by
      rw [heq]
      exact @MeasurableSet.iInter _ _ _ _ _ fun i => (hm _) (hA i)
    exact (hpi_meas hU).inter hS
  have hH_le : Hc ≤ mAmb := by
    rw [hHc_def]
    apply sup_le
    · apply sup_le
      · intro S hS
        rw [MeasurableSpace.measurableSet_comap] at hS
        obtain ⟨B0, hB0, rfl⟩ := hS
        have hB0amb : MeasurableSet B0 := hFle u _ hB0
        exact hpi_meas hB0amb
      · apply iSup_le
        intro i
        apply iSup_le
        intro _ S hS
        rw [MeasurableSpace.measurableSet_comap] at hS
        obtain ⟨A0, hA0, rfl⟩ := hS
        exact (hm i) hA0
    · apply MeasurableSpace.generateFrom_le
      intro S hS
      obtain ⟨N, hN, hNQ, hsub⟩ := hS
      have hQS : Q S = 0 := measure_mono_null hsub hNQ
      have hSm : @NullMeasurableSet OmegaExt mAmb S Q :=
        @NullMeasurableSet.of_null OmegaExt mAmb Q S hQS
      haveI := hQcomp
      exact hSm.measurable_of_complete
  -- Full Dynkin induction from generators + nulls (part28 pattern).
  have hEmptyMeas : @MeasurableSet OmegaExt Hc ∅ := Hc.measurableSet_empty
  have hEmpty : Q {z : OmegaExt | z ∈ (∅ : Set OmegaExt) ∧
      (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} = Q ∅ * Cprod := by simp
  have hBasicMeas : ∀ (t : Set OmegaExt), t ∈ gen ∪ nulls → @MeasurableSet OmegaExt Hc t := by
    intro t ht
    rw [hH_eq]
    exact MeasurableSpace.measurableSet_generateFrom ht
  have hBasic : ∀ (t : Set OmegaExt) (ht : t ∈ gen ∪ nulls),
      Q {z : OmegaExt | z ∈ t ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} = Q t * Cprod := by
    intro t ht
    rcases ht with hgen | hnull
    · exact hgen_indep t hgen
    · exact hnull_indep t hnull
  have hCompl : ∀ (t : Set OmegaExt) (htm : @MeasurableSet OmegaExt Hc t),
      Q {z : OmegaExt | z ∈ t ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} = Q t * Cprod →
      Q {z : OmegaExt | z ∈ tᶜ ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} = Q tᶜ * Cprod := by
    intro t htm ht
    have htMeas : @MeasurableSet OmegaExt mAmb t := hH_le t htm
    have hsub : {z : OmegaExt | z ∈ tᶜ ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} =
        {z : OmegaExt | (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} \
        {z : OmegaExt | z ∈ t ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} := by
      ext z; simp; tauto
    have hsubSet : {z : OmegaExt | z ∈ t ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} ⊆
        {z : OmegaExt | (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} := by
      intro z hz; exact hz.2
    have hInterMeas : @MeasurableSet OmegaExt mAmb
        {z : OmegaExt | z ∈ t ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} :=
      htMeas.inter hSufMeas
    have hcompl : Q tᶜ = 1 - Q t := by
      rw [measure_compl htMeas (measure_ne_top Q _), measure_univ]
    rw [hsub, MeasureTheory.measure_sdiff hsubSet hInterMeas.nullMeasurableSet (measure_ne_top Q _), hTot, ht, hcompl]
    rw [ENNReal.sub_mul (fun _ _ => hCtop)]
    simp
  have hUnion : ∀ (f : Nat → Set OmegaExt), Pairwise (Function.onFun Disjoint f) →
      ∀ (hfm : ∀ i, @MeasurableSet OmegaExt Hc (f i)),
      (∀ i, Q {z : OmegaExt | z ∈ f i ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} = Q (f i) * Cprod) →
      Q {z : OmegaExt | z ∈ ⋃ i, f i ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} =
        Q (⋃ i, f i) * Cprod := by
    intro f hdisj hfm hi
    have heq : {z : OmegaExt | z ∈ ⋃ i, f i ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} =
        ⋃ i, {z : OmegaExt | z ∈ f i ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨i, h⟩, hrs⟩
        exact ⟨i, h, hrs⟩
      · rintro ⟨i, h, hrs⟩
        exact ⟨⟨i, h⟩, hrs⟩
    have hfMeas : ∀ i, @MeasurableSet OmegaExt mAmb (f i) := fun i => hH_le (f i) (hfm i)
    have hdisj' : Pairwise (Function.onFun Disjoint
        (fun i => {z : OmegaExt | z ∈ f i ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))})) := by
      intro i j hij
      have h := hdisj hij
      simp only [Function.onFun] at h ⊢
      exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left h
    have hInterMeas : ∀ i, @MeasurableSet OmegaExt mAmb
        {z : OmegaExt | z ∈ f i ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} :=
      fun i => (hfMeas i).inter hSufMeas
    rw [heq, measure_iUnion hdisj' hInterMeas, measure_iUnion hdisj hfMeas]
    simp only [hi]
    rw [← ENNReal.tsum_mul_right]
  intro B' hB'
  exact MeasurableSpace.induction_on_inter hH_eq hpi hEmpty hBasic hCompl hUnion B' hB'

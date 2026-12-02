-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.stratifiedBaseFieldsWithMarksForMarkedExtension
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T03:45:01.201797+00:00
-- url     : https://prove2.me/submissions/238a8a27-ebfd-4a61-89ba-fef72cd5db70

-- Child H+marks for f9e E150 split: product extension + Exp/IID/MarkPath + coarse base fields.
-- Imports mission-linked Proved 69e genuinely; parent f9e will import this child toward f7d (no stranded).
-- Split discipline: single file, >5 lines, <250 lines; parent f9e will import this child toward f7d (no stranded).
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_69.hex_e7.Thm_Kyprianou_Ch06_WorkerC2_completeProductMarkExtension
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F)
    (lambda : Real) (hl : 0 < lambda)
    (N : NNReal → Omega → Nat)
    (hNmeas : ∀ t, @Measurable Omega Nat (F t) inferInstance (N t)) :
    ∃ (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt),
      letI : MeasurableSpace OmegaExt := mExt
      ∃ (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
        (marks : Nat → OmegaExt → NNReal)
        (H : NNReal → Nat → MeasurableSpace OmegaExt),
        IsProbabilityMeasure Q ∧ Q.IsComplete ∧ Measurable pi ∧ Measure.map pi Q = P ∧
        (∀ i, Measurable (marks i)) ∧
        (∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} =
          ENNReal.ofReal (Real.exp (-lambda * (t : Real)))) ∧
        (∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) →
          Q {z | ∀ i : Fin k, marks i z ∈ A i} =
            ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
        (∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
          (∀ i, MeasurableSet (A i)) → MeasurableSet B →
          Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
            P B * Q {z | ∀ i : Fin k, marks i z ∈ A i}) ∧
        (∀ j, Monotone (fun t => H t j)) ∧
        (∀ t, Monotone (H t)) ∧
        (∀ t j, H t j ≤ mExt) ∧
        (∀ t j (A : Set OmegaExt), Q A = 0 → @MeasurableSet OmegaExt (H t j) A) ∧
        (∀ t j, @Measurable OmegaExt Nat (H t j) inferInstance (fun z => N t (pi z))) ∧
        (∀ t j i, i ≤ j → @Measurable OmegaExt NNReal (H t j) inferInstance (marks i)) := by
  obtain ⟨OmegaExt, mExt, Q, pi, marks, hQprob, hQcomp, hpi_meas, hpi_map,
    hm_meas, hExp, hIID, hMarkPath⟩ :=
    Kyprianou.Ch06.WorkerC2.completeProductMarkExtension P lambda hl
  let Nnull : MeasurableSpace OmegaExt :=
    { MeasurableSet' := fun A => Q A = 0 ∨ Q Aᶜ = 0
      measurableSet_empty := by simp
      measurableSet_compl := by
        intro A hA
        cases hA with
        | inl h => exact Or.inr (by simpa using h)
        | inr h => exact Or.inl (by simpa using h)
      measurableSet_iUnion := by
        intro A hA
        by_cases hex : ∃ n, Q (A n)ᶜ = 0
        · obtain ⟨n0, hn0⟩ := hex
          refine Or.inr ?_
          have hsub : (⋃ n, A n)ᶜ ⊆ (A n0)ᶜ := by
            intro x hx hmem
            exact hx (Set.mem_iUnion.mpr ⟨n0, hmem⟩)
          have hnull : Q (⋃ n, A n)ᶜ = 0 := measure_mono_null hsub hn0
          simpa using hnull
        · push Not at hex
          refine Or.inl ?_
          have hall : ∀ n, Q (A n) = 0 := fun n => (hA n).resolve_right (hex n)
          exact measure_iUnion_null hall }
  let base : NNReal → MeasurableSpace OmegaExt := fun t => MeasurableSpace.comap pi (F t)
  let mksup : Nat → MeasurableSpace OmegaExt := fun j =>
    ⨆ (i : Nat), (if i ≤ j then MeasurableSpace.comap (marks i) inferInstance else ⊥)
  let H : NNReal → Nat → MeasurableSpace OmegaExt := fun t j => base t ⊔ mksup j ⊔ Nnull
  have hbase_mono : Monotone base := by
    intro s t hst
    apply MeasurableSpace.comap_mono
    exact hF.1 hst
  have hmksup_mono : Monotone mksup := by
    intro j1 j2 hle
    apply iSup_mono
    intro i
    by_cases h1 : i ≤ j1
    · have h2 : i ≤ j2 := le_trans h1 hle
      simp only [h1, if_true, h2, if_true, le_refl]
    · simp only [h1, if_false]
      exact bot_le
  have hHmono : ∀ j, Monotone (fun t => H t j) := by
    intro j s t hst
    unfold H
    apply sup_le_sup
    · apply sup_le_sup
      · exact hbase_mono hst
      · exact le_refl _
    · exact le_refl _
  have hJmono : ∀ t, Monotone (H t) := by
    intro t j1 j2 hle
    unfold H
    apply sup_le_sup
    · apply sup_le_sup
      · exact le_refl _
      · exact hmksup_mono hle
    · exact le_refl _
  have hbase_le : ∀ t, base t ≤ mExt := by
    intro t A hA
    obtain ⟨B, hB, rfl⟩ := hA
    have hBorig : @MeasurableSet Omega _ B := hF.2 t _ hB
    exact hpi_meas hBorig
  have hmksup_le : ∀ j, mksup j ≤ mExt := by
    intro j
    apply iSup_le
    intro i
    by_cases hi : i ≤ j
    · simp only [hi, if_true]
      intro A hA
      obtain ⟨B, hB, rfl⟩ := hA
      exact hm_meas i hB
    · simp only [hi, if_false]
      exact bot_le
  have hNnull_le : Nnull ≤ mExt := by
    intro A hA
    cases hA with
    | inl h => exact hQcomp.out' A h
    | inr h => exact (hQcomp.out' _ h).of_compl
  have hHle : ∀ t j, H t j ≤ mExt := by
    intro t j
    apply sup_le
    · apply sup_le
      · exact hbase_le t
      · exact hmksup_le j
    · exact hNnull_le
  have hHnull : ∀ t j (A : Set OmegaExt), Q A = 0 → @MeasurableSet OmegaExt (H t j) A := by
    intro t j A hA
    have hNmem : @MeasurableSet OmegaExt Nnull A := Or.inl hA
    exact (le_sup_right : Nnull ≤ H t j) _ hNmem
  have hbase_le_H : ∀ t j, base t ≤ H t j := fun t j => le_sup_left.trans le_sup_left
  have hmksup_le_H : ∀ t j, mksup j ≤ H t j := fun t j => le_sup_right.trans le_sup_left
  have hHN : ∀ t j, @Measurable OmegaExt Nat (H t j) inferInstance
      (fun z => N t (pi z)) := by
    intro t j s hs
    have hpre : @MeasurableSet Omega (F t) ((N t) ⁻¹' s) := hNmeas t hs
    have hcomap : @MeasurableSet OmegaExt (base t) ((fun z => N t (pi z)) ⁻¹' s) := by
      have heq : (fun z => N t (pi z)) ⁻¹' s = pi ⁻¹' ((N t) ⁻¹' s) := rfl
      rw [heq]
      exact ⟨_, hpre, rfl⟩
    exact (hbase_le_H t j) _ hcomap
  have hHM : ∀ t j i, i ≤ j → @Measurable OmegaExt NNReal (H t j) inferInstance (marks i) := by
    intro t j i hij s hs
    have hcomap : @MeasurableSet OmegaExt (MeasurableSpace.comap (marks i) inferInstance) ((marks i) ⁻¹' s) :=
      ⟨s, hs, rfl⟩
    have hle1 : MeasurableSpace.comap (marks i) inferInstance ≤ mksup j := by
      have hfi : (if i ≤ j then MeasurableSpace.comap (marks i) inferInstance else ⊥)
          = MeasurableSpace.comap (marks i) inferInstance := by simp [hij]
      have hle : (if i ≤ j then MeasurableSpace.comap (marks i) inferInstance else ⊥) ≤ mksup j := by
        unfold mksup
        exact le_iSup (fun i => if i ≤ j then MeasurableSpace.comap (marks i) inferInstance else ⊥) i
      rwa [hfi] at hle
    exact (le_trans hle1 (hmksup_le_H t j)) _ hcomap
  exact ⟨OmegaExt, mExt, Q, pi, marks, H, hQprob, hQcomp, hpi_meas, hpi_map, hm_meas,
    hExp, hIID, hMarkPath, hHmono, hJmono, hHle, hHnull, hHN, hHM⟩

-- Prove2me | solution 1 for RobustTechReg.debut_ae_measurableSet
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:18:13.398004+00:00
-- url     : https://prove2.me/submissions/93010739-e412-4d4d-bb1f-5887aab4effb

import Mathlib
import Theorems.hex_01.hex_2d.Thm_MeasureTheory_isStoppingTime_debut

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option warn.classDefReducibility false

open MeasureTheory Filter Topology Set

namespace RobustTechReg

namespace DebutAug

variable {Ω ι : Type*}

/-- Sets a.s. equal to an `m`-measurable set, as a σ-algebra on the completion type. -/
def augSpace {m0 : MeasurableSpace Ω} (m : MeasurableSpace Ω) (P : @Measure Ω m0) :
    MeasurableSpace (@NullMeasurableSpace Ω m0 P) where
  MeasurableSet' A := ∃ B : Set Ω, MeasurableSet[m] B ∧ A =ᵐ[P] B
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω m, EventuallyEq.rfl⟩
  measurableSet_compl A := fun ⟨B, hB, hAB⟩ => ⟨Bᶜ, hB.compl, hAB.compl⟩
  measurableSet_iUnion f hf := by
    choose B hB hfB using hf
    exact ⟨⋃ n, B n, MeasurableSet.iUnion hB, Filter.EventuallyEq.countable_iUnion hfB⟩

/-- The augmentation `F_t ∨ 𝒩_P`, on the completion type. -/
def augFil [Preorder ι] [m0 : MeasurableSpace Ω] (F : Filtration ι m0) (P : Measure Ω) :
    Filtration ι (NullMeasurableSpace.instMeasurableSpace (μ := P)) where
  seq t := augSpace (F t) P
  mono' s t h A := by
    rintro ⟨B, hB, hAB⟩
    exact ⟨B, F.mono h B hB, hAB⟩
  le' t A := by
    rintro ⟨B, hB, hAB⟩
    exact (MeasurableSet.nullMeasurableSet (μ := P) (F.le t B hB)).congr hAB.symm

theorem augFil_complete [Preorder ι] [m0 : MeasurableSpace Ω] (F : Filtration ι m0)
    (P : Measure Ω) : (augFil F P).IsComplete P.completion :=
  ⟨fun s hs t => ⟨∅, @MeasurableSet.empty Ω (F t), ae_eq_empty.2 (by
    exact hs)⟩⟩

theorem augFil_rc [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [FirstCountableTopology ι] [m0 : MeasurableSpace Ω] (F : Filtration ι m0)
    [hF : F.IsRightContinuous] (P : Measure Ω) : (augFil F P).IsRightContinuous := by
  refine ⟨fun i => ?_⟩
  rw [Filtration.rightCont_apply]
  split_ifs with hnb
  · intro A hA
    have hwit : ∀ j, i < j → ∃ B : Set Ω, MeasurableSet[F j] B ∧ A =ᵐ[P] B := fun j hj =>
      (iInf₂_le j hj : (⨅ j > i, augFil F P j) ≤ augFil F P j) A hA
    obtain ⟨x, hx⟩ := (𝓝[>] i).exists_seq_tendsto
    have hx' := tendsto_nhdsWithin_iff.1 hx
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 hx'.2
    set y : ℕ → ι := fun n => x (n + N0) with hy
    have hyi : ∀ n, i < y n := fun n => hN0 (n + N0) (by omega)
    have hyt : Tendsto y atTop (𝓝 i) := (tendsto_add_atTop_iff_nat N0).2 hx'.1
    choose B hBm hAB using fun n => hwit (y n) (hyi n)
    set C : Set Ω := ⋂ N : ℕ, ⋃ n ≥ N, B n with hC
    have hAC : A =ᵐ[P] C := by
      filter_upwards [ae_all_iff.2 hAB] with ω hω
      apply propext
      change ω ∈ A ↔ ω ∈ C
      simp only [hC, mem_iInter, mem_iUnion, exists_prop]
      constructor
      · intro hA N
        exact ⟨N, le_rfl, by have := hω N; change (ω ∈ A) = (ω ∈ B N) at this; rwa [← this]⟩
      · intro h
        obtain ⟨n, -, hn⟩ := h 0
        have := hω n; change (ω ∈ A) = (ω ∈ B n) at this; rwa [this]
    have hCj : ∀ j, i < j → MeasurableSet[F j] C := by
      intro j hj
      obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hyt.eventually (Iio_mem_nhds hj))
      have heq : C = ⋂ N : ℕ, ⋃ n ≥ N + N1, B n := by
        ext ω
        simp only [hC, mem_iInter, mem_iUnion, exists_prop]
        constructor
        · intro h N
          exact h (N + N1)
        · intro h N
          obtain ⟨n, hn, hb⟩ := h N
          exact ⟨n, by omega, hb⟩
      rw [heq]
      refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
        MeasurableSet.iUnion fun hn => ?_
      exact F.mono (hN1 n (by omega)).le _ (hBm n)
    have hCi : MeasurableSet[F i] C := by
      apply Filtration.IsRightContinuous.measurableSet
      rw [Filtration.rightCont_apply, if_pos hnb]
      simp only [MeasurableSpace.measurableSet_iInf]
      exact fun j hj => hCj j hj
    exact ⟨C, hCi, hAC⟩
  · exact le_rfl

end DebutAug
end RobustTechReg

open RobustTechReg

theorem solution {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace ι]
    [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [PolishSpace ι] [BorelSpace ι]
    (P : Measure Ω) [IsFiniteMeasure P] (F : Filtration ι mΩ) [F.IsRightContinuous]
    (E : Set (ι × Ω)) (hE : ProgMeasurableSet E F) (n t : ι) :
    ∃ B : Set Ω, MeasurableSet[F t] B ∧ {ω | debut E n ω ≤ t} =ᵐ[P] B := by
  haveI := DebutAug.augFil_complete F P
  haveI := DebutAug.augFil_rc F P
  haveI : IsFiniteMeasure P.completion :=
    ⟨measure_lt_top P univ⟩
  have hE' : ProgMeasurableSet (𝓕 := DebutAug.augFil F P) E := by
    intro s
    refine (hE s).mono ?_
    refine sup_le_sup le_rfl (MeasurableSpace.comap_mono ?_)
    intro A hA
    exact ⟨A, hA, EventuallyEq.rfl⟩
  exact isStoppingTime_debut (P := P.completion) (𝓕 := DebutAug.augFil F P) hE' n t


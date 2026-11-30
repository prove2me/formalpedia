-- Prove2me | solution 1 for MeasureTheory.IsStoppingTime.decompositon
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:45:39.522306+00:00
-- url     : https://prove2.me/submissions/9d17b8bd-5f25-4c8e-80f7-04e452ff691c

import Definitions.hex_d9.hex_a4.Def_BrownianMotion_StochasticIntegral_PredictableTime_F001
import Theorems.hex_35.hex_87.Thm_MeasureTheory_IsPredictableTime_const
import Theorems.hex_98.hex_2f.Thm_MeasureTheory_IsPredictableTime_isStoppingTime
import Theorems.hex_2a.hex_c1.Thm_MeasureTheory_IsStoppingTime_measurableSet_lt_top
import Theorems.hex_f9.hex_21.Thm_MeasureTheory_isStoppingTime_piecewise_top
open ProbabilityTheory ENNReal Filter
open scoped Topology
open MeasureTheory
variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]
  {τ σ : Ω → WithTop ι} {A : Set Ω}
variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}
variable {mΩ} {P : Measure Ω}
theorem solution
    [∀ ω (s : Set Ω), Decidable (ω ∈ s)] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [IsFiniteMeasure P] (hτ : IsStoppingTime 𝓕 τ) :
    ∃ A, MeasurableSet[hτ.measurableSpace] A ∧ A ⊆ {ω | τ ω < ⊤} ∧
      IsAccessibleTime 𝓕 (A.piecewise τ (fun _ ↦ ⊤)) ∧
      IsInacessibleTime 𝓕 (Aᶜ.piecewise τ (fun _ ↦ ⊤)) P := by
  classical
  let S := {x : ℝ≥0∞ | ∃ σ : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (σ n)) ∧
    x = P (⋃ n, {ω | τ ω = σ n ω ∧ σ n ω < ⊤})}
  have hS : S.Nonempty := ⟨_, ⟨fun _ _ ↦ ⊥, fun _ ↦ .const 𝓕 ⊥, rfl⟩⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_seq_tendsto_sSup hS (OrderTop.bddAbove S)
  simp only [Set.mem_ofPred_eq, S] at hu3
  choose σ hσ1 hσ2 using hu3
  let A n k := {ω | τ ω = σ n k ω ∧ σ n k ω < ⊤}
  have mA n k : MeasurableSet[hτ.measurableSpace] (A n k) := by
    have : {ω | τ ω = σ n k ω ∧ σ n k ω < ⊤} = {ω | τ ω = σ n k ω ∧ τ ω < ⊤} := by grind
    simp_rw [A, this, Set.ofPred_and]
    exact (hτ.measurableSet_eq_stopping_time (hσ1 n k).isStoppingTime).inter
      hτ.measurableSet_lt_top
  let B := ⋃ n, ⋃ k, A n k
  have mB : MeasurableSet[hτ.measurableSpace] B := .iUnion fun n ↦ .iUnion fun k ↦ (mA n k)
  refine ⟨B, mB, by simp +contextual [A, B], ⟨isStoppingTime_piecewise_top hτ mB, ?_⟩,
    ⟨isStoppingTime_piecewise_top hτ mB.compl, fun π hπ ↦ ?_⟩⟩
  · obtain ⟨φ, hφ⟩ := exists_surjective_nat (ℕ × ℕ)
    refine ⟨fun n ↦ σ (φ n).1 (φ n).2, fun n ↦ hσ1 _ _, fun tω h ↦ ?_⟩
    simp only [stochGraph, Set.piecewise, Set.mem_iUnion, Set.mem_ofPred_eq, B, A] at h ⊢
    split_ifs at h with h'
    · obtain ⟨n, k, h1, h2⟩ := h'
      obtain ⟨i, hi⟩ := hφ (n, k)
      use i
      simp_all
    · contradiction
  · have : {ω | Bᶜ.piecewise τ (fun x ↦ ⊤) ω = π ω ∧ π ω < ⊤} =
        (Bᶜ ∩ {ω | τ ω = π ω ∧ π ω < ⊤}) := by
      ext ω
      simp only [Set.piecewise, Set.compl_iUnion, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_ofPred_eq, not_and, not_lt, top_le_iff, Set.mem_inter_iff, B, A]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · split_ifs at h with h'
        · exact ⟨fun k n h'' ↦ h' _ _ h'', h.1, h.2⟩
        · grind
      · split_ifs with h'
        · exact ⟨h.2.1, h.2.2⟩
        · grind
    rw [this]
    by_contra!
    have key n : u n + P (Bᶜ ∩ {ω | τ ω = π ω ∧ π ω < ⊤}) ≤ sSup S := by
      refine le_trans (b := u n + P ((⋃ k, A n k)ᶜ ∩ {ω | τ ω = π ω ∧ π ω < ⊤})) ?_ ?_
      · gcongr 4 with
        exact Set.subset_iUnion (fun m ↦ ⋃ k, {ω | τ ω = σ m k ω ∧ σ m k ω < ⊤}) n
      refine le_sSup_of_le (b := P ((⋃ k, A n k) ∪ {ω | τ ω = π ω ∧ π ω < ⊤})) ?_ ?_
      · obtain ⟨φ, hφ⟩ := exists_surjective_nat (ℕ ⊕ Unit)
        refine ⟨fun k ↦ Sum.elim (σ n) (fun _ ↦ π) (φ k), fun k ↦ ?_, ?_⟩
        · simp only
          cases φ k with
          | inl l => exact hσ1 n l
          | inr _ => exact hπ
        congr with ω
        simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, A]
        constructor
        · rintro (⟨i, hi1, hi2⟩ | ⟨h1, h2⟩)
          · obtain ⟨j, hj⟩ := hφ (.inl i)
            use j
            simp_all
          · obtain ⟨j, hj⟩ := hφ (.inr ())
            use j
            simp_all
        · rintro ⟨i, hi1, hi2⟩
          cases hi : φ i with
          | inl j =>
            left
            use j
            simp_all
          | inr _ =>
            right
            simp_all
      · grw [hσ2, ← measure_union, measure_mono]
        · grind
        · grind
        refine .inter (.compl (.iUnion (fun k ↦ hτ.measurableSpace_le _ (mA n k)))) ?_
        · rw [Set.ofPred_and]
          refine (hτ.measurableSpace_le _
              (hτ.measurableSet_eq_stopping_time hπ.isStoppingTime)).inter ?_
          exact measurableSet_Iio.preimage hπ.isStoppingTime.measurable'
    have final := le_of_tendsto' (hu2.add_const _) key
    suffices sSup S < sSup S by grind
    calc
    sSup S
      < sSup S + P (Bᶜ ∩ {ω | τ ω = π ω ∧ π ω < ⊤}) := by
        grw [← pos_of_ne_zero this, add_zero]
        apply ne_top_of_le_ne_top (b := P Set.univ)
        · simp
        · rw [sSup_le_iff]
          rintro - ⟨_, _, rfl⟩
          exact measure_mono (by simp)
    _ ≤ sSup S := final

-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.many_unclean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:15:58.169677+00:00
-- url     : https://prove2.me/submissions/fc52b712-07e1-45b8-b19a-e381082a2f27

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

open Classical in
theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J k : ℕ) (F : Fin J → Set Ω) (hmeas : ∀ j, MeasurableSet (F j)) (hind : iIndepSet F μ)
    (q : ℝ) (hF : ∀ j, μ.real (F j) ≤ q) :
    μ.real {ω | k ≤ (Finset.univ.filter (fun j => ω ∈ F j)).card} ≤ (J.choose k : ℝ) * q ^ k := by
  have hsub : {ω | k ≤ (Finset.univ.filter (fun j => ω ∈ F j)).card} ⊆
      ⋃ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin J)), ⋂ j ∈ S, F j := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hω
    simp only [Set.mem_iUnion, Set.mem_iInter]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩, fun j hj => ?_⟩
    exact (Finset.mem_filter.mp (hS hj)).2
  have hind' := (iIndepSet_iff_meas_biInter hmeas).mp hind
  have hq0 : ∀ S : Finset (Fin J), μ.real (⋂ j ∈ S, F j) ≤ q ^ S.card := by
    intro S
    rw [measureReal_def, hind' S, ENNReal.toReal_prod]
    calc ∏ j ∈ S, (μ (F j)).toReal = ∏ j ∈ S, μ.real (F j) := rfl
      _ ≤ ∏ _j ∈ S, q := Finset.prod_le_prod (fun j _ => measureReal_nonneg) (fun j _ => hF j)
      _ = q ^ S.card := by rw [Finset.prod_const]
  calc μ.real {ω | k ≤ (Finset.univ.filter (fun j => ω ∈ F j)).card}
      ≤ μ.real (⋃ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin J)), ⋂ j ∈ S, F j) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin J)), μ.real (⋂ j ∈ S, F j) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin J)), q ^ k := by
        apply Finset.sum_le_sum
        intro S hS
        have := hq0 S
        rwa [(Finset.mem_powersetCard.mp hS).2] at this
    _ = (J.choose k : ℝ) * q ^ k := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

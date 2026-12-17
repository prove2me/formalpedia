-- Prove2me | solution 1 for WhitneyEmbedding.dim_one_component_arc_or_circle
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T09:33:24.934354+00:00
-- url     : https://prove2.me/submissions/28fb72b4-82b5-42c1-8309-aa5cde1a5621
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_f7.hex_00.Thm_WhitneyEmbedding_dim_one_local_arc
import Theorems.hex_26.hex_7e.Thm_WhitneyEmbedding_dim_one_union_two_arcs
import Theorems.hex_49.hex_12.Thm_WhitneyEmbedding_dim_one_iUnion_arcs
import Theorems.hex_d5.hex_55.Thm_WhitneyEmbedding_exists_chain_enumeration
open Function Filter Module Set Topology
open scoped Manifold ContDiff

/-- `U` is an arc: smoothly diffeomorphic to `(-1, 1)`. -/
private def IsArc' {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [T2Space M] [SecondCountableTopology M] (U : Set M) : Prop :=
  ∃ ψ : M → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ ∧ ψ '' U = Ioo (-1) 1 ∧
    IsEmbedding (U.restrict ψ) ∧ ∀ y ∈ U, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ψ y)

/-- `U` is a circle: smoothly diffeomorphic to `S¹`. -/
private def IsCircle' {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [T2Space M] [SecondCountableTopology M] (U : Set M) : Prop :=
  ∃ ψ : M → EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡 1) (𝓡 2) ∞ ψ ∧
    ψ '' U = Metric.sphere 0 1 ∧ IsEmbedding (U.restrict ψ) ∧
    ∀ y ∈ U, Injective (mfderiv (𝓡 1) (𝓡 2) ψ y)

theorem solution
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [T2Space M] [SecondCountableTopology M]
    (C : Set M) (hC : IsClopen C) (hCc : IsConnected C) :
    (∃ ψ : M → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ ∧ ψ '' C = Ioo (-1) 1 ∧
      IsEmbedding ((C).restrict ψ) ∧ ∀ y ∈ C, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ψ y)) ∨
    (∃ ψ : M → EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡 1) (𝓡 2) ∞ ψ ∧
      ψ '' C = Metric.sphere 0 1 ∧ IsEmbedding ((C).restrict ψ) ∧
      ∀ y ∈ C, Injective (mfderiv (𝓡 1) (𝓡 2) ψ y)) := by
  classical
  have hCo := hC.isOpen
  -- cover `C` by arcs contained in `C`
  have hloc : ∀ y : C, ∃ U : Set M, U ⊆ C ∧ (y : M) ∈ U ∧ IsOpen U ∧ IsArc' U :=
    fun y => WhitneyEmbedding.dim_one_local_arc C hCo y y.2
  choose U hUC hyU hUo hUa using hloc
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  obtain ⟨y0, hy0⟩ := hCc.nonempty
  have hmemT : ∀ y : C, ∃ z ∈ T, (y : M) ∈ U z := by
    intro y
    have : (y : M) ∈ ⋃ z, U z := mem_iUnion.2 ⟨y, hyU y⟩
    rw [← hTU] at this
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 this
    exact ⟨z, hz, hyz⟩
  have hTne : T.Nonempty := by
    obtain ⟨z, hz, -⟩ := hmemT ⟨y0, hy0⟩
    exact ⟨z, hz⟩
  obtain ⟨σ, hσ⟩ := hTc.exists_eq_range hTne
  have hAC : ⋃ i, U (σ i) = C := by
    apply Subset.antisymm (iUnion_subset fun i => hUC _)
    intro y hy
    obtain ⟨z, hz, hyz⟩ := hmemT ⟨y, hy⟩
    rw [hσ] at hz
    obtain ⟨i, rfl⟩ := hz
    exact mem_iUnion.2 ⟨i, hyz⟩
  -- enumerate the arcs so that each one meets the union of the previous ones
  obtain ⟨τ, hτs, hτch⟩ := WhitneyEmbedding.exists_chain_enumeration C hCc (fun i => U (σ i))
    (fun i => hUo _) (fun i => ⟨_, hyU _⟩) hAC
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Set M, ∀ k, B k = ⋃ i ≤ k, U (σ (τ i)) := ⟨_, fun _ => rfl⟩
  have hBo : ∀ k, IsOpen (B k) := fun k => by
    rw [hB]; exact isOpen_biUnion fun i _ => hUo _
  have hBC : ∀ k, B k ⊆ C := fun k => by
    rw [hB]; exact iUnion₂_subset fun i _ => hUC _
  have hBsucc : ∀ k, B (k + 1) = B k ∪ U (σ (τ (k + 1))) := fun k => by
    rw [hB, hB]; exact biUnion_le_succ _ k
  have hB0 : B 0 = U (σ (τ 0)) := by
    rw [hB]; ext z; simp
  by_cases hcirc : ∃ k, IsCircle' (B k)
  · -- some finite union is a circle; being compact and open it is all of `C`
    right
    obtain ⟨k, ψ, hψ, himg, hemb, hd⟩ := hcirc
    have hBk : IsCompact (B k) := by
      have hr : range ((B k).restrict ψ) = ψ '' (B k) := by
        ext z; simp only [mem_range, Subtype.exists, mem_image]
        exact ⟨fun ⟨a, b, h⟩ => ⟨a, b, h⟩, fun ⟨a, b, h⟩ => ⟨a, b, h⟩⟩
      rw [isCompact_iff_isCompact_univ, hemb.isCompact_iff, image_univ, hr, himg]
      exact isCompact_sphere 0 1
    have hz : (U (σ (τ 0)) : Set M).Nonempty := ⟨_, hyU _⟩
    have hBne : (C ∩ B k).Nonempty := by
      obtain ⟨z, hz⟩ := hz
      have hzB : z ∈ B k := by
        rw [hB]; exact mem_iUnion₂.2 ⟨0, Nat.zero_le _, hz⟩
      exact ⟨z, hBC k hzB, hzB⟩
    have hCB : C ⊆ B k :=
      hCc.isPreconnected.subset_isClopen ⟨hBk.isClosed, hBo k⟩ hBne
    have hBeq : B k = C := (hBC k).antisymm hCB
    rw [← hBeq]
    exact ⟨ψ, hψ, himg, hemb, hd⟩
  · -- every finite union is an arc, and so is their increasing union
    left
    push Not at hcirc
    have harc : ∀ k, IsArc' (B k) := by
      intro k
      induction k with
      | zero => rw [hB0]; exact hUa _
      | succ k ih =>
        rcases WhitneyEmbedding.dim_one_union_two_arcs (B k) (U (σ (τ (k + 1)))) (hBo k)
          (hUo _) ih (hUa _) (by rw [inter_comm, hB]; exact hτch k) with h | h
        · rw [hBsucc]; exact h
        · exact absurd (by rw [hBsucc]; exact h) (hcirc (k + 1))
    have hmono : Monotone B := fun a b hab => by
      rw [hB, hB]; exact biUnion_subset_biUnion_left fun i hi => le_trans hi hab
    have hUB : ⋃ k, B k = C := by
      apply Subset.antisymm (iUnion_subset hBC)
      intro y hy
      rw [← hAC] at hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      obtain ⟨k, rfl⟩ := hτs j
      refine mem_iUnion.2 ⟨k, ?_⟩
      rw [hB]
      exact mem_iUnion₂.2 ⟨k, le_rfl, hj⟩
    rw [← hUB]
    exact WhitneyEmbedding.dim_one_iUnion_arcs B hmono hBo harc

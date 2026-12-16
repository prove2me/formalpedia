-- Prove2me | solution 2 for WhitneyEmbedding.exists_generic_linear_self_transverse_immersion
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:13:37.335238+00:00
-- url     : https://prove2.me/submissions/5d988fed-297e-4e21-96b0-96442d5cc8d8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_f0.hex_4a.Thm_WhitneyEmbedding_residual_linear_comp_immersion
import Theorems.hex_2f.hex_8d.Thm_WhitneyEmbedding_residual_linear_comp_self_transverse_of_le
open Function Filter Module Set Topology
open scoped Manifold ContDiff

/-- For `v ≠ 0` and a nontrivial target, `{L | L v ≠ 0}` is open and dense,
hence residual. -/
private lemma residual_apply_ne_zero (N k : ℕ) (hk : 1 ≤ k)
    (v : EuclideanSpace ℝ (Fin N)) (hv : v ≠ 0) :
    ∀ᶠ L in residual (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)),
      L v ≠ 0 := by
  classical
  set H := EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)
  let ev : H →L[ℝ] EuclideanSpace ℝ (Fin k) := ContinuousLinearMap.apply ℝ _ v
  let S : Submodule ℝ H := LinearMap.ker ev.toLinearMap
  have hS : S ≠ ⊤ := by
    intro hS
    let w : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single (⟨0, hk⟩ : Fin k) 1
    let L0 : H := (innerSL ℝ v).smulRight w
    have hL0 : L0 ∈ S := hS ▸ Submodule.mem_top
    have h0 : L0 v = 0 := hL0
    have hw : w ≠ 0 := by
      intro h
      have := congrArg (fun z : EuclideanSpace ℝ (Fin k) => z ⟨0, hk⟩) h
      simp [w] at this
    have : (inner ℝ v v) • w = 0 := by rw [← h0]; rfl
    rcases smul_eq_zero.mp this with h | h
    · exact hv (inner_self_eq_zero.mp h)
    · exact hw h
  have hint : interior (S : Set H) = ∅ := by
    by_contra h
    exact hS (Submodule.eq_top_of_nonempty_interior' S (Set.nonempty_iff_ne_empty.mpr h))
  have hdense : Dense ((S : Set H)ᶜ) := interior_eq_empty_iff_dense_compl.mp hint
  have hopen : IsOpen ((S : Set H)ᶜ) :=
    (S.closed_of_finiteDimensional).isOpen_compl
  filter_upwards [residual_of_dense_open hopen hdense] with L hL
  exact hL

theorem solution (n : ℕ) (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N))
    (hG : ContMDiff (𝓡 n) (𝓡 N) ∞ G) (hGi : Injective G)
    (hGd : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) G x))
    (v : EuclideanSpace ℝ (Fin N)) (hv : v ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)),
      L v ≠ 0 ∧
      (∀ x, Injective (mfderiv (𝓡 n) (𝓡 (2 * n)) (L ∘ G) x)) ∧
      (∀ x y, x ≠ y → (L ∘ G) x = (L ∘ G) y →
        Submodule.span ℝ
          ((Set.range (mfderiv (𝓡 n) (𝓡 (2 * n)) (L ∘ G) x) ∪
            Set.range (mfderiv (𝓡 n) (𝓡 (2 * n)) (L ∘ G) y) :
              Set (EuclideanSpace ℝ (Fin (2 * n))))) = ⊤) := by
  have hA := WhitneyEmbedding.residual_linear_comp_immersion n N G hG hGd (2 * n) le_rfl
  have hB := WhitneyEmbedding.residual_linear_comp_self_transverse_of_le n N G hG hGi (2 * n) le_rfl
  have hC := residual_apply_ne_zero N (2 * n) (by omega) v hv
  obtain ⟨L, ⟨hLA, hLB⟩, hLC⟩ := (dense_of_mem_residual ((hA.and hB).and hC)).nonempty
  exact ⟨L, hLC, hLA, hLB⟩

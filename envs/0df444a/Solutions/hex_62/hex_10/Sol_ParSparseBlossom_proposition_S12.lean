-- Prove2me | solution 1 for ParSparseBlossom.proposition_S12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:53:03.658489+00:00
-- url     : https://prove2.me/submissions/7e4fe0e9-40db-413d-8930-4c5737812726

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering
import Theorems.hex_bf.hex_20.Thm_ParSparseBlossom_proposition_S9

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

open ParSparseBlossom
open WGraph

/-- Proposition S12 (arXiv:2609.12262v1, p. 22), `N_k ⊆ 𝒩_k`: for scale sequences satisfying
(S47) (monotonically increasing, `b^E_k ≥ d^E_k > 0`) and every faulty-edge set `N`, the level-`k`
clustered (residual) set `N_k` is contained in the level-`k` isolated set `𝒩_k`, for every `k`. -/
theorem solution {V : Type*} (W : WGraph V) (hpos : W.PosWeights) (dE bE : ℕ → ℝ)
    (hsc : ScaleSeq dE bE) (N : Set W.G.edgeSet) :
    ∀ k : ℕ, W.eResid dE bE N k ⊆ W.eIsol dE bE N k := by
  have step : ∀ k : ℕ, W.eResid dE bE N (k + 1) ⊆ W.eIsol dE bE N (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro e he
      simpa [WGraph.eResid, WGraph.eIsol] using he
    | succ k ih =>
      show W.eResid dE bE N (k + 2) ⊆ W.eIsol dE bE N (k + 2)
      intro e he
      simp only [WGraph.eResid, Set.mem_diff, Set.mem_setOf_eq] at he
      obtain ⟨he1, he2⟩ := he
      simp only [WGraph.eIsol, Set.mem_diff, Set.mem_setOf_eq]
      refine ⟨ih he1, ?_⟩
      intro hiso
      apply he2
      have hd := (hsc.2 (k + 1) (by omega)).1
      have hcl := proposition_S9 W hpos _ _ ih e he1 (dE (k + 1) / 2)
        (bE (k + 1) + dE (k + 1) / 2) (by linarith) hiso
      have e1 : 2 * (dE (k + 1) / 2) = dE (k + 1) := by ring
      have e2 : bE (k + 1) + dE (k + 1) / 2 - dE (k + 1) / 2 = bE (k + 1) := by ring
      rw [e1, e2] at hcl
      exact hcl
  intro k
  cases k with
  | zero =>
    intro e he
    simpa [WGraph.eResid, WGraph.eIsol] using he
  | succ k => exact step k

-- Prove2me | solution 1 for CompetitiveChores.RichFamily.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T14:35:17.751384+00:00
-- url     : https://prove2.me/submissions/a0f65139-5959-4491-a178-a48d8f51758c

import Mathlib
import Definitions.hex_e4.hex_22.Def_CompetitiveChores_RichFamily_Setting
import Definitions.hex_4d.hex_83.Def_CompetitiveChores_RichFamily_Graphs
open CompetitiveChores.RichFamily

variable {n m : ℕ}

/-- Lemma 22 (agent-item parity), p. 23: `MWW_{non-lonely}(v) = MWW_{non-lonely}(v^T)`, the bipartite
graphs on `([n], [m])` and `([m], [n])` being identified by swapping the ends of each edge. -/
theorem solution (hn : 0 < n) (hm : 0 < m) (v : Fin n → Fin m → ℝ) (hv : ∀ i j, v i j < 0) :
    transposeGraph '' mwwNonLonely v = mwwNonLonely (transposeValues v) := by
  classical
  have swapMem {a b : ℕ} (G : Finset (Fin a × Fin b)) (i : Fin a) (j : Fin b) :
      (j, i) ∈ transposeGraph G ↔ (i, j) ∈ G := by
    simp [transposeGraph]
  have transTwice {a b : ℕ} (G : Finset (Fin a × Fin b)) : transposeGraph (transposeGraph G) = G := by
    ext ⟨i, j⟩; rw [swapMem, swapMem]
  have forward {a b : ℕ} (ha : 0 < a) (w : Fin a → Fin b → ℝ)
      (hw : ∀ i j, w i j < 0) (G : Finset (Fin a × Fin b)) (hG : G ∈ mwwNonLonely w) :
      transposeGraph G ∈ mwwNonLonely (transposeValues w) := by
    rcases hG with ⟨⟨τ, hτ, rfl⟩, hrow⟩
    have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
    have amin (j : Fin b) : ∃ i : Fin a, ∀ k, τ i * |w i j| ≤ τ k * |w k j| := by
      obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun i => τ i * |w i j|) Finset.univ_nonempty
      exact ⟨i, fun k => hi k (Finset.mem_univ _)⟩
    choose idx hidx using amin
    let c (j : Fin b) := τ (idx j) * |w (idx j) j|
    have hc (j : Fin b) : 0 < c j := mul_pos (hτ _) (abs_pos.mpr (hw _ _).ne)
    have edge (i : Fin a) (j : Fin b) : (i, j) ∈ mwwGraph w τ ↔ τ i * |w i j| = c j := by
      simp only [mwwGraph, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => le_antisymm (h _) (hidx j i), fun h k => h ▸ hidx j k⟩
    have ratio (i : Fin a) (j : Fin b) : 1 / τ i ≤ |w i j| / c j := by
      apply (div_le_div_iff₀ (hτ _) (hc _)).2; simpa [mul_comm] using hidx j i
    have tight (i : Fin a) (j : Fin b) : |w i j| / c j = 1 / τ i ↔ τ i * |w i j| = c j := by
      rw [div_eq_div_iff (hc _).ne' (hτ _).ne']; simp [mul_comm]
    refine ⟨⟨fun j => 1 / c j, fun j => one_div_pos.mpr (hc j), ?_⟩, ?_⟩
    · ext ⟨j, i⟩
      rw [swapMem, edge]
      change _ ↔ (j, i) ∈ Finset.univ.filter (fun e : Fin b × Fin a => ∀ k, 1 / c e.1 * |w e.2 e.1| ≤ 1 / c k * |w e.2 k|)
      rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and, one_div, ← div_eq_inv_mul]
      constructor
      · intro h k; rw [(tight i j).2 h]; exact ratio i k
      · intro h; obtain ⟨k, hk⟩ := hrow i
        have he := (tight i k).2 ((edge i k).1 hk)
        exact (tight i j).1 (le_antisymm ((h k).trans he.le) (ratio i j))
    · intro j; exact ⟨idx j, (swapMem _ _ _).2 ((edge _ _).2 rfl)⟩
  apply Set.Subset.antisymm
  · rintro G ⟨H, hH, rfl⟩; exact forward hn v hv H hH
  · intro G hG
    exact ⟨transposeGraph G, forward hm (transposeValues v) (fun j i => hv i j) G hG, transTwice G⟩

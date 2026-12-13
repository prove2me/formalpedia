-- Prove2me | solution 1 for FracColorLocal.KrFree.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:23:25.425941+00:00
-- url     : https://prove2.me/submissions/fee29a71-3d75-429d-b3a3-494974230e53

import Mathlib
import Definitions.hex_a2.hex_19.Def_OAI_Combinatorics_CliqueFree_WeightedGraph

open OAI.CliqueFreeIndependence.WeightedGraph

theorem w14_FracColorLocal_KrFree_lemma_5_3_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ v, 0 < w v) (Q : ℝ) (hQ : 1 ≤ Q) :
    ∀ n : ℕ, ∀ Y : Finset V, Y.Nonempty → (∀ s : Finset V, s ⊆ Y → ¬ G.IsNClique (n + 2) s) →
    ∃ C : Finset V, C ⊆ Y ∧ C.Nonempty ∧
      (Q ^ n)⁻¹ * mass w Y ≤ mass w C ∧
      ∀ v ∈ C, mass w (neighbors G v ∩ C) ≤ mass w C / Q := by
  have hQ0 : 0 < Q := by linarith
  have mpos : ∀ Y : Finset V, Y.Nonempty → 0 < mass w Y := fun Y hY =>
    Finset.sum_pos (fun v _ => hw v) hY
  intro n
  induction n with
  | zero =>
    intro Y hY hfree
    refine ⟨Y, subset_rfl, hY, by simp, ?_⟩
    intro v hv
    have he : neighbors G v ∩ Y = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rw [Finset.mem_inter, mem_neighbors] at hu
      apply hfree {v, u} (by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hv
        · exact hu.2)
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, Finset.card_pair hu.1.ne⟩
      rw [Finset.coe_pair, SimpleGraph.isClique_pair]
      exact fun _ => hu.1
    rw [he]
    have : mass w (∅ : Finset V) = 0 := by simp [mass]
    rw [this]
    exact div_nonneg (mpos Y hY).le hQ0.le
  | succ n ih =>
    intro Y hY hfree
    by_cases h : ∀ v ∈ Y, mass w (neighbors G v ∩ Y) ≤ mass w Y / Q
    · refine ⟨Y, subset_rfl, hY, ?_, h⟩
      have h1 : (Q ^ (n + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hQ)
      nlinarith [mpos Y hY]
    · push Not at h
      obtain ⟨v, hv, hlt⟩ := h
      have hY' : (neighbors G v ∩ Y).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        rw [he] at hlt
        have : mass w (∅ : Finset V) = 0 := by simp [mass]
        rw [this] at hlt
        exact absurd hlt (not_lt.mpr (div_nonneg (mpos Y hY).le hQ0.le))
      obtain ⟨C, hC, hCne, hm, hloc⟩ := ih (neighbors G v ∩ Y) hY' (by
        intro s hs hcl
        apply hfree (insert v s)
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hv
          · exact (Finset.mem_inter.mp (hs hx)).2
        · exact hcl.insert (fun b hb => by
            have := (Finset.mem_inter.mp (hs hb)).1
            rwa [mem_neighbors] at this))
      refine ⟨C, hC.trans Finset.inter_subset_right, hCne, ?_, hloc⟩
      have hpos : 0 < (Q ^ n)⁻¹ := by positivity
      calc (Q ^ (n + 1))⁻¹ * mass w Y = (Q ^ n)⁻¹ * (mass w Y / Q) := by
            rw [pow_succ]; field_simp
        _ ≤ (Q ^ n)⁻¹ * mass w (neighbors G v ∩ Y) :=
            mul_le_mul_of_nonneg_left hlt.le hpos.le
        _ ≤ mass w C := hm

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (hr : 2 ≤ r) (G : SimpleGraph V)
    (hG : G.CliqueFree r) (w : V → ℝ) (hw : ∀ v, 0 < w v) (Y : Finset V) (hY : Y.Nonempty)
    (Q : ℝ) (hQ : 1 ≤ Q) :
    ∃ C : Finset V, C ⊆ Y ∧ C.Nonempty ∧
      (Q ^ (r - 2))⁻¹ * mass w Y ≤ mass w C ∧
      ∀ v ∈ C, mass w (neighbors G v ∩ C) ≤ mass w C / Q := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  simpa using w14_FracColorLocal_KrFree_lemma_5_3_aux G w hw Q hQ n Y hY (fun s _ => hG s)

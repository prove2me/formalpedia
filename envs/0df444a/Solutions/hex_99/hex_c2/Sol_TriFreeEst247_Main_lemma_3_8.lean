-- Prove2me | solution 1 for TriFreeEst247.Main.lemma_3_8
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:21:55.022561+00:00
-- url     : https://prove2.me/submissions/f6e95a3d-6905-4db0-96b4-4e66941ac83f

import Mathlib
import Definitions.hex_e3.hex_d9.Def_TriFreeEst247_Main_BlockUpdates

open TriFreeEst247.Main

theorem solution : ¬ (∀ {n : ℕ} (_hn : 3 ≤ n) (G : Graph n) (lam η : ℝ)
    (_hlam : 0 ≤ lam) (_hη : 0 < η ∧ η < 1 / 10)
    (c : Fin n → Fin (colorCount η)) (i : Fin (colorCount η))
    (H : EdgeSet n) (_hH : H ⊆ coloredEdges G c),
    expectedIncrease (t := sampleCount lam η) G lam c i H ≤
      lam * ((edgeBlock G c i).card : ℝ) /
        (2 * (n : ℝ)^2 * Real.sqrt (sampleCount lam η : ℝ))) := by
  intro h
  have hL : 0 < colorCount (1 / 20 : ℝ) := by
    unfold colorCount; apply Nat.ceil_pos.2; norm_num
  set c0 : Fin (colorCount (1 / 20 : ℝ)) := ⟨0, hL⟩
  have key := h (n := 3) (le_refl 3) (⊤ : Graph 3) 0 (1 / 20) (le_refl 0) (by norm_num)
    (fun _ => c0) c0 ∅ (Finset.empty_subset _)

  have hcol : coloredEdges (⊤ : Graph 3) (fun _ => c0) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    unfold coloredEdges at he
    rw [Finset.mem_sdiff] at he
    apply he.2
    unfold monochromatic
    rw [Finset.mem_filter]
    refine ⟨he.1, ?_⟩
    induction e using Sym2.ind with
    | h x y => exact ⟨x, y, rfl, rfl⟩
  have hupd : ∀ u : Fin (sampleCount 0 (1 / 20 : ℝ)) → Fin 3,
      update (⊤ : Graph 3) 0 (fun _ => c0) c0 ∅ u = ∅ := by
    intro u
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    unfold update at he
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter] at he
    rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp at h1
    · unfold edgeBlock at h1
      rw [Finset.mem_filter, hcol] at h1
      exact absurd h1.1 (Finset.notMem_empty _)
  unfold expectedIncrease at key
  simp only [hupd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  set J := score (⊤ : Graph 3) 0 (edges ⊤ \ ∅) with hJ
  have hJpos : 0 < J := by
    rw [hJ]
    unfold score edgeDensity
    simp only [zero_mul, add_zero, Finset.sdiff_empty]
    apply div_pos _ (by norm_num)
    have : s((0 : Fin 3), 1) ∈ edges (⊤ : Graph 3) := by
      unfold edges; simp
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  set N : ℝ := (Fintype.card (Fin (sampleCount 0 (1 / 20 : ℝ)) → Fin 3) : ℝ) with hN
  have hN2 : 2 ≤ N := by
    rw [hN, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have ht : 1 ≤ sampleCount 0 (1 / 20 : ℝ) := by
      unfold sampleCount; apply Nat.one_le_iff_ne_zero.2; apply (Nat.ceil_pos.2 _).ne'; norm_num
    have : 3 ≤ 3 ^ sampleCount 0 (1 / 20 : ℝ) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ sampleCount 0 (1 / 20 : ℝ) := Nat.pow_le_pow_right (by norm_num) ht
    push_cast
    exact_mod_cast (by omega : 2 ≤ 3 ^ sampleCount 0 (1 / 20 : ℝ))
  simp only [zero_mul, zero_div] at key
  rw [div_le_iff₀ (by linarith)] at key
  nlinarith

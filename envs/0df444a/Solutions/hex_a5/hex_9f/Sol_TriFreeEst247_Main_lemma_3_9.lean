-- Prove2me | solution 1 for TriFreeEst247.Main.lemma_3_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:21:47.364956+00:00
-- url     : https://prove2.me/submissions/e790962f-f98c-4b79-ba77-ea9858616f8f

import Mathlib
import Theorems.hex_7f.hex_60.Thm_TriFreeEst247_Main_lemma_3_5
import Theorems.hex_22.hex_a0.Thm_TriFreeEst247_Aux_lemma_3_8_avg

open TriFreeEst247.Main

namespace FD39

lemma sum_resample {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] (k : ι)
    (F : (ι → X) → ℝ) :
    (Fintype.card X : ℝ) * ∑ u, F u = ∑ u, ∑ w, F (Function.update u k w) := by
  let e : (ι → X) × X ≃ (ι → X) × X :=
    { toFun := fun p => (Function.update p.1 k p.2, p.1 k)
      invFun := fun p => (Function.update p.1 k p.2, p.1 k)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  have h1 : ∑ p : (ι → X) × X, F (Function.update p.1 k p.2) = ∑ p : (ι → X) × X, F p.1 :=
    Fintype.sum_equiv e _ _ (fun p => rfl)
  have h2 : ∑ u, ∑ w, F (Function.update u k w) =
      ∑ p : (ι → X) × X, F (Function.update p.1 k p.2) := by
    rw [Fintype.sum_prod_type]
  rw [h2, h1, Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, Finset.mul_sum]

lemma update_sub {n L t : ℕ} (G : Graph n) (lam : ℝ) (c : Fin n → Fin L)
    (i : Fin L) (H : EdgeSet n) (u : Fin t → Fin n) :
    update G lam c i H u ⊆ H ∪ edgeBlock G c i := by
  intro e he
  unfold update at he
  rcases Finset.mem_union.1 he with h | h
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.1 h).1
  · exact Finset.mem_union_right _ (Finset.mem_filter.1 h).1

lemma ret_succ {n : ℕ} (G : Graph n) (lam η : ℝ)
    (c : Fin n → Fin (colorCount η)) (Dstar : EdgeSet n)
    (u : Fin (colorCount η) → Fin (sampleCount lam η) → Fin n) (k : Fin (colorCount η)) :
    retainedAfter G lam η c Dstar u (k.val + 1) =
      update G lam c k (retainedAfter G lam η c Dstar u k.val) (u k) := by
  simp [retainedAfter, k.isLt]

lemma ret_sub {n : ℕ} (G : Graph n) (lam η : ℝ)
    (c : Fin n → Fin (colorCount η)) (Dstar : EdgeSet n)
    (u : Fin (colorCount η) → Fin (sampleCount lam η) → Fin n) :
    ∀ k, retainedAfter G lam η c Dstar u k ⊆ coloredEdges G c := by
  intro k
  induction k with
  | zero =>
    show edges G \ (Dstar ∪ monochromatic G c) ⊆ edges G \ monochromatic G c
    exact Finset.sdiff_subset_sdiff (le_refl _) Finset.subset_union_right
  | succ k ih =>
    by_cases h : k < colorCount η
    · have := ret_succ G lam η c Dstar u ⟨k, h⟩
      simp only at this
      rw [this]
      refine (update_sub G lam c _ _ _).trans (Finset.union_subset ih ?_)
      unfold edgeBlock
      exact Finset.filter_subset _ _
    · have : retainedAfter G lam η c Dstar u (k + 1) = retainedAfter G lam η c Dstar u k := by
        simp [retainedAfter, h]
      rw [this]; exact ih

lemma ret_dep {n : ℕ} (G : Graph n) (lam η : ℝ)
    (c : Fin n → Fin (colorCount η)) (Dstar : EdgeSet n) :
    ∀ k (u u' : Fin (colorCount η) → Fin (sampleCount lam η) → Fin n),
      (∀ j : Fin (colorCount η), j.val < k → u j = u' j) →
      retainedAfter G lam η c Dstar u k = retainedAfter G lam η c Dstar u' k := by
  intro k
  induction k with
  | zero => intro u u' _; rfl
  | succ k ih =>
    intro u u' huu
    have hk := ih u u' (fun j hj => huu j (Nat.lt_succ_of_lt hj))
    by_cases h : k < colorCount η
    · rw [ret_succ G lam η c Dstar u ⟨k, h⟩, ret_succ G lam η c Dstar u' ⟨k, h⟩]
      simp only
      rw [hk, huu ⟨k, h⟩ (Nat.lt_succ_self k)]
    · have e1 : ∀ v, retainedAfter G lam η c Dstar v (k + 1) =
          retainedAfter G lam η c Dstar v k := fun v => by simp [retainedAfter, h]
      rw [e1, e1, hk]

lemma sum_blocks {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) :
    ∑ i, ((edgeBlock G c i).card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  classical
  have h1 : ∑ i, (edgeBlock G c i).card ≤ (coloredEdges G c).card := by
    have hb : (Finset.univ.biUnion fun i => edgeBlock G c i) ⊆ coloredEdges G c := by
      intro e he
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 he
      unfold edgeBlock at hi
      exact (Finset.mem_filter.1 hi).1
    have hd : (↑(Finset.univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint fun i => edgeBlock G c i := by
      intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e hei hej
      unfold edgeBlock at hei hej
      obtain ⟨-, x, y, rfl, hxy⟩ := Finset.mem_filter.1 hei
      obtain ⟨-, x', y', he', hxy'⟩ := Finset.mem_filter.1 hej
      apply hij
      rw [← hxy, ← hxy']
      rcases Sym2.eq_iff.1 he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; unfold blockIndex; exact add_comm _ _
    rw [← Finset.card_biUnion hd]
    exact Finset.card_le_card hb
  have h2 : (coloredEdges G c).card ≤ (edges G).card := by
    unfold coloredEdges; exact Finset.card_le_card Finset.sdiff_subset
  have h3 : (edges G).card ≤ n.choose 2 := by
    unfold edges
    have := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G)
    simpa using this
  have h4 : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  calc ∑ i, ((edgeBlock G c i).card : ℝ) = ((∑ i, (edgeBlock G c i).card : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast h1.trans (h2.trans h3)
    _ ≤ _ := h4

end FD39

open FD39

theorem solution {n : ℕ} (hn : 3 ≤ n) (G : Graph n) (lam η : ℝ)
    (hlam : 0 ≤ lam) (hη : 0 < η ∧ η < 1 / 10)
    (c : Fin n → Fin (colorCount η)) (hc : balanced c)
    (Dstar : EdgeSet n) (hD : Dstar ⊆ edges G) (hopt : score G lam Dstar = scoreOpt G lam) :
    ∃ u : Fin (colorCount η) → Fin (sampleCount lam η) → Fin n,
      score G lam (finalDeletion G lam η c Dstar u) ≤ scoreOpt G lam + η / 2 := by
  classical
  obtain ⟨hη0, hη1⟩ := hη
  have hL2 : 2 / η ≤ ((colorCount η) : ℝ) := Nat.le_ceil _
  have hLpos : (0 : ℝ) < (colorCount η) := lt_of_lt_of_le (by positivity) hL2
  have hL1 : 1 ≤ (colorCount η) := by exact_mod_cast (show (1:ℝ) ≤ (colorCount η) by
    rcases Nat.eq_zero_or_pos (colorCount η) with h | h
    · rw [h] at hLpos; simp at hLpos
    · exact_mod_cast h)
  have ht : (1 + lam) ^ 2 / η ^ 2 ≤ ((sampleCount lam η) : ℝ) := Nat.le_ceil _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)

  let R : (Fin (colorCount η) → Fin (sampleCount lam η) → Fin n) → ℕ → EdgeSet n := fun u k => retainedAfter G lam η c Dstar u k
  let f : ℕ → (Fin (colorCount η) → Fin (sampleCount lam η) → Fin n) → ℝ := fun k u => score G lam (edges G \ R u k)
  let B : Fin (colorCount η) → ℝ := fun i =>
    lam * ((edgeBlock G c i).card : ℝ) / (2 * (n : ℝ) ^ 2 * Real.sqrt ((sampleCount lam η) : ℝ))
  let N : ℝ := (Fintype.card (Fin (colorCount η) → Fin (sampleCount lam η) → Fin n) : ℝ)
  have hN : 0 < N := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact Nat.cast_pos.2 Fintype.card_pos

  have step : ∀ k : Fin (colorCount η), ∑ u, (f (k.val + 1) u - f k.val u) ≤ N * B k := by
    intro k
    set W : ℝ := (Fintype.card (Fin (sampleCount lam η) → Fin n) : ℝ) with hW
    have hWpos : 0 < W := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact Nat.cast_pos.2 Fintype.card_pos
    have key := sum_resample k (fun u => f (k.val + 1) u - f k.val u)
    have hupd : ∀ u w, R (Function.update u k w) k.val = R u k.val := by
      intro u w
      apply ret_dep
      intro j hj
      have : j ≠ k := fun h => by rw [h] at hj; exact lt_irrefl _ hj
      simp [Function.update_of_ne this]
    let X : EdgeSet n → ℝ := fun H =>
      (∑ w : Fin (sampleCount lam η) → Fin n,
        (score G lam (edges G \ update G lam c k H w) - score G lam (edges G \ H))) / W
    have hinner : ∀ u, ∑ w, (f (k.val + 1) (Function.update u k w) - f k.val (Function.update u k w))
        = W * X (R u k.val) := by
      intro u
      simp only [X]
      rw [mul_comm, div_mul_cancel₀ _ hWpos.ne']
      apply Finset.sum_congr rfl
      intro w _
      simp only [f]
      rw [show R (Function.update u k w) (k.val + 1) =
          update G lam c k (R (Function.update u k w) k.val) ((Function.update u k w) k) from
            ret_succ G lam η c Dstar _ k]
      rw [hupd u w]
      simp
    have hbound : ∀ u, X (R u k.val) ≤ B k := by
      intro u
      exact TriFreeEst247.Aux.lemma_3_8_avg hn G lam η hlam ⟨hη0, hη1⟩ c k (R u k.val)
        (ret_sub G lam η c Dstar u _)
    have h1 : W * ∑ u, (f (k.val + 1) u - f k.val u) ≤ W * (N * B k) := by
      rw [key]
      simp_rw [hinner]
      calc ∑ u, W * X (R u k.val)
          ≤ ∑ _u : Fin (colorCount η) → Fin (sampleCount lam η) → Fin n, W * B k :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hbound u) hWpos.le
        _ = W * (N * B k) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    exact le_of_mul_le_mul_left h1 hWpos

  have tele : ∑ u, f (colorCount η) u - ∑ u, f 0 u ≤ N * ∑ i, B i := by
    have := Finset.sum_range_sub (fun k => ∑ u, f k u) (colorCount η)
    rw [← this, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k => ∑ u, f (k + 1) u - ∑ u, f k u)]
    apply Finset.sum_le_sum
    intro k _
    rw [← Finset.sum_sub_distrib]
    exact step k

  have hmono_sub : monochromatic G c ⊆ edges G := by
    unfold monochromatic; exact Finset.filter_subset _ _
  have hf0 : ∀ u, f 0 u = score G lam (Dstar ∪ monochromatic G c) := by
    intro u
    show score G lam (edges G \ (edges G \ (Dstar ∪ monochromatic G c))) = _
    rw [Finset.sdiff_sdiff_eq_self (Finset.union_subset hD hmono_sub)]
  have h35 := lemma_3_5 hn hL1 G lam hlam c
  have hS0 : score G lam (Dstar ∪ monochromatic G c) ≤ scoreOpt G lam + η / 4 := by
    have a := h35.2.2 Dstar hD
    have b := h35.1 hc
    have hm : edgeDensity (monochromatic G c) ≤ η / 4 := by
      unfold edgeDensity
      rw [div_le_iff₀ (by positivity)]
      calc ((monochromatic G c).card : ℝ) ≤ (n : ℝ) ^ 2 / (2 * (colorCount η)) := b
        _ ≤ η / 4 * (n : ℝ) ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have : 2 ≤ η * (colorCount η) := by
            rw [div_le_iff₀ hη0] at hL2; linarith
          nlinarith [sq_nonneg (n : ℝ)]
    linarith
  have hB : ∑ i, B i ≤ η / 4 := by
    have hsq : (1 + lam) / η ≤ Real.sqrt (sampleCount lam η) := by
      have : ((1 + lam) / η) ^ 2 ≤ ((sampleCount lam η) : ℝ) := by rw [div_pow]; exact ht
      exact (le_abs_self _).trans (Real.abs_le_sqrt this)
    have hst : 0 < Real.sqrt (sampleCount lam η) := lt_of_lt_of_le (by positivity) hsq
    have : ∑ i, B i = lam / (2 * (n : ℝ) ^ 2 * Real.sqrt (sampleCount lam η)) * ∑ i, ((edgeBlock G c i).card : ℝ) := by
      simp only [B]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [this]
    have hsb := sum_blocks G c
    calc lam / (2 * (n : ℝ) ^ 2 * Real.sqrt (sampleCount lam η)) * ∑ i, ((edgeBlock G c i).card : ℝ)
        ≤ lam / (2 * (n : ℝ) ^ 2 * Real.sqrt (sampleCount lam η)) * ((n : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hsb (by positivity)
      _ = lam / (4 * Real.sqrt (sampleCount lam η)) := by field_simp; ring
      _ ≤ η / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          rw [div_le_iff₀ hη0] at hsq
          nlinarith

  have hsum : ∑ u, f (colorCount η) u ≤ ∑ _u : Fin (colorCount η) → Fin (sampleCount lam η) → Fin n, (scoreOpt G lam + η / 2) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e0 : ∑ u, f 0 u = N * score G lam (Dstar ∪ monochromatic G c) := by
      simp_rw [hf0]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : ∑ u, f (colorCount η) u ≤ N * (score G lam (Dstar ∪ monochromatic G c) + ∑ i, B i) := by
      rw [mul_add]; linarith
    calc ∑ u, f (colorCount η) u ≤ N * (score G lam (Dstar ∪ monochromatic G c) + ∑ i, B i) := this
      _ ≤ N * (scoreOpt G lam + η / 2) := by
          apply mul_le_mul_of_nonneg_left _ hN.le; linarith
  have hne : (Finset.univ : Finset (Fin (colorCount η) → Fin (sampleCount lam η) → Fin n)).Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact Finset.univ_nonempty
  obtain ⟨u, -, hu⟩ := Finset.exists_le_of_sum_le hne hsum
  exact ⟨u, hu⟩

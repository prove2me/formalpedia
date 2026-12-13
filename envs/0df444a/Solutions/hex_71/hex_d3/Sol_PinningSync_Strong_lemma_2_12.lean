-- Prove2me | solution 1 for PinningSync.Strong.lemma_2_12
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T12:23:53.864674+00:00
-- url     : https://prove2.me/submissions/9efc1c65-4384-421b-a150-ab53fb7ded8d

import Mathlib
import Definitions.hex_9c.hex_c1.Def_PinningSync_Strong_Setting

open Matrix

theorem pin212_aux {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (hG : PinningSync.Strong.IsCouplingMatrix G)
    (hirr : PinningSync.Strong.IsIrred G) :
    ∃ x : Fin N → ℝ, (∀ i, 0 < x i) ∧ Gᵀ *ᵥ x = 0 := by
  obtain ⟨hoff, hrow⟩ := hG
  rcases isEmpty_or_nonempty (Fin N) with hE | hne
  · exact ⟨fun _ => 1, fun i => (hE.false i).elim, by ext i; exact (hE.false i).elim⟩
  have hdet : G.det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      obtain ⟨i⟩ := hne
      have := congrFun h i
      simp at this
    · ext i
      simpa [Matrix.mulVec, dotProduct] using hrow i
  obtain ⟨x, hx0, hx⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 (by rw [Matrix.det_transpose]; exact hdet : Gᵀ.det = 0)
  have hxj : ∀ j, ∑ i, G i j * x i = 0 := by
    intro j
    have := congrFun hx j
    simpa [Matrix.mulVec, dotProduct] using this
  have hdiag : ∀ j, G j j ≤ 0 := by
    intro j
    have h1 := hrow j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h1
    have : 0 ≤ ∑ i ∈ Finset.univ.erase j, G j i :=
      Finset.sum_nonneg (fun i hi => hoff j i (Finset.ne_of_mem_erase hi).symm)
    linarith
  have hc : ∀ j, 0 ≤ ∑ i, G i j * |x i| := by
    intro j
    have h1 := hxj j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have h2 : |∑ i ∈ Finset.univ.erase j, G i j * x i| ≤ ∑ i ∈ Finset.univ.erase j, G i j * |x i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl ?_))
      intro i hi
      rw [abs_mul, abs_of_nonneg (hoff i j (Finset.ne_of_mem_erase hi))]
    have h3 : ∑ i ∈ Finset.univ.erase j, G i j * x i = -(G j j * x j) := by linarith
    rw [h3, abs_neg, abs_mul, abs_of_nonpos (hdiag j)] at h2
    nlinarith [abs_nonneg (x j)]
  have hsum : ∑ j, ∑ i, G i j * |x i| = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [← Finset.sum_mul, hrow, zero_mul]
  have hc0 : ∀ j, ∑ i, G i j * |x i| = 0 := by
    intro j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc j)).1 hsum j (Finset.mem_univ j)
  refine ⟨fun i => |x i|, ?_, ?_⟩
  · by_contra hcon
    simp only [not_forall, not_lt] at hcon
    obtain ⟨j0, hj0⟩ := hcon
    have hj0' : |x j0| = 0 := le_antisymm hj0 (abs_nonneg _)
    classical
    set S : Finset (Fin N) := Finset.univ.filter (fun i => 0 < |x i|) with hS
    have hzero : ∀ i j, i ∈ S → j ∉ S → G i j = 0 := by
      intro i j hi hj
      have hjz : |x j| = 0 := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact le_antisymm hj (abs_nonneg _)
      have hnn : ∀ k ∈ Finset.univ, 0 ≤ G k j * |x k| := by
        intro k _
        by_cases hk : k = j
        · subst hk; simp [hjz]
        · exact mul_nonneg (hoff k j hk) (abs_nonneg _)
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (hc0 j) i (Finset.mem_univ i)
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hi.ne'
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra h; simp only [not_exists, not_not] at h; exact hx0 (funext h)
      exact ⟨i, by simp [hS, hi]⟩
    have hj0S : j0 ∉ S := by
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact hj0
    have hSlt : S.card < N := by
      have := Finset.card_lt_univ_of_notMem hj0S
      simpa using this
    apply hirr
    set m := S.card with hm
    have c1 : Fintype.card {i : Fin N // i.val < m} = Fintype.card {i : Fin N // i ∈ S} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      have h1 : (Finset.univ.filter (fun i : Fin N => i.val < m)).card = m := by
        rw [Fin.card_filter_val_lt]; omega
      have h2 : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by ext; simp
      rw [h1, h2]
    have c2 : Fintype.card {i : Fin N // ¬ i.val < m} = Fintype.card {i : Fin N // i ∉ S} := by
      have a := Fintype.card_subtype_compl (fun i : Fin N => i.val < m)
      have b := Fintype.card_subtype_compl (fun i : Fin N => i ∈ S)
      simp only [Fintype.card_fin] at a b
      rw [a, b, c1]
    let e1 := Fintype.equivOfCardEq c1
    let e2 := Fintype.equivOfCardEq c2
    let σ : Equiv.Perm (Fin N) :=
      ((Equiv.sumCompl (fun i : Fin N => i.val < m)).symm.trans (Equiv.sumCongr e1 e2)).trans
        (Equiv.sumCompl (fun i : Fin N => i ∈ S))
    refine ⟨σ, m, ?_, by omega, ?_⟩
    · have := hSne.card_pos; omega
    · intro i j hi hj
      apply hzero
      · have : σ i = (e1 ⟨i, hi⟩).1 := by
          have hs : (Equiv.sumCompl (fun i : Fin N => i.val < m)).symm i = Sum.inl ⟨i, hi⟩ := by
            rw [Equiv.symm_apply_eq]; rfl
          simp [σ, hs]
        rw [this]; exact (e1 ⟨i, hi⟩).2
      · have hj' : ¬ j.val < m := by omega
        have : σ j = (e2 ⟨j, hj'⟩).1 := by
          have hs : (Equiv.sumCompl (fun i : Fin N => i.val < m)).symm j = Sum.inr ⟨j, hj'⟩ := by
            rw [Equiv.symm_apply_eq]; rfl
          simp [σ, hs]
        rw [this]; exact (e2 ⟨j, hj'⟩).2
  · ext j
    have := hc0 j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this

theorem pin212_entry {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (ξ : Fin N → ℝ) (i j : Fin N) :
    PinningSync.Strong.Ghat G ξ i j = (1 / 2 : ℝ) * (ξ i * G i j + G j i * ξ j) := by
  simp [PinningSync.Strong.Ghat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.add_apply]

open Matrix in
theorem solution {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (hG : PinningSync.Strong.IsCouplingMatrix G)
    (hirr : PinningSync.Strong.IsIrred G) :
    ∃ ξ : Fin N → ℝ, (∀ i, 0 < ξ i) ∧ (PinningSync.Strong.Ghat G ξ)ᵀ = PinningSync.Strong.Ghat G ξ ∧
      (∀ i, ∑ j, PinningSync.Strong.Ghat G ξ i j = 0) ∧ (∀ i, ∑ j, PinningSync.Strong.Ghat G ξ j i = 0) := by
  obtain ⟨ξ, hp, hξ⟩ := pin212_aux G hG hirr
  have hs : ∀ i, ∑ j, G j i * ξ j = 0 := by
    intro i
    have := congrFun hξ i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  have hsym : ∀ i j, PinningSync.Strong.Ghat G ξ i j = PinningSync.Strong.Ghat G ξ j i := by
    intro i j
    rw [pin212_entry, pin212_entry]; ring
  have hrow : ∀ i, ∑ j, PinningSync.Strong.Ghat G ξ i j = 0 := by
    intro i
    simp only [pin212_entry]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hG.2 i, hs i]
    simp
  refine ⟨ξ, hp, ?_, hrow, ?_⟩
  · ext i j; exact hsym j i
  · intro i
    simp only [← hsym i]
    exact hrow i

-- Prove2me | solution 1 for ShapleyFair.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:38:27.484559+00:00
-- url     : https://prove2.me/submissions/de3b84e1-106e-42c7-aac1-b3e7f26c8b2b

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

open ShapleyFair Finset

private def agents {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :=
  A.map π.symm.toEmbedding

private lemma mem_agents {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (i : Fin n) :
    i ∈ agents π A ↔ π i ∈ A := by
  simp [agents]

private lemma rank_sum {n : ℕ} (f : Finset (Fin n) → Fin n → ℝ)
    (A : Finset (Fin n)) (k : Fin n) (hk : k ∈ A) :
    (A.card : ℝ) * (∑ π : Equiv.Perm (Fin n), f (agents π A) (π.symm k)) =
      ∑ π : Equiv.Perm (Fin n), ∑ i ∈ agents π A, f (agents π A) i := by
  have same (j : Fin n) (hj : j ∈ A) :
      (∑ π : Equiv.Perm (Fin n), f (agents π A) (π.symm k)) =
        ∑ π : Equiv.Perm (Fin n), f (agents π A) (π.symm j) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap k j)) _ _ fun π => ?_
    change _ = f (agents (Equiv.swap k j * π) A) ((Equiv.swap k j * π).symm j)
    have ha : agents (Equiv.swap k j * π) A = agents π A := by
      ext i
      rw [mem_agents, mem_agents, Equiv.Perm.mul_apply]
      by_cases hi : π i = k
      · simp [hi, hk, hj]
      by_cases hi' : π i = j
      · simp [hi', hk, hj]
      rw [Equiv.swap_apply_of_ne_of_ne hi hi']
    rw [ha]
    have he : (Equiv.swap k j * π).symm j = π.symm k := by
      rw [Equiv.symm_apply_eq]
      simp [Equiv.Perm.mul_apply]
    rw [he]
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_congr rfl same).trans ?_
  rw [sum_comm]
  exact sum_congr rfl fun π _ => (sum_map A π.symm.toEmbedding (f (agents π A))).symm

private noncomputable def rankMean {n : ℕ} (f : Finset (Fin n) → Fin n → ℝ) (k : Fin n) :=
  (∑ π : Equiv.Perm (Fin n), f (agents π (Iic k)) (π.symm k)) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

private lemma by_rank {n : ℕ} (f : Finset (Fin n) → Fin n → ℝ) :
    (∑ i, (∑ π : Equiv.Perm (Fin n), f (insert i (predecessors π i)) i) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) = ∑ k, rankMean f k := by
  unfold rankMean
  rw [← sum_div, ← sum_div, sum_comm, sum_comm (s := univ) (t := univ (α := Equiv.Perm (Fin n)))]
  congr 1
  apply sum_congr rfl
  intro π _
  refine Fintype.sum_equiv π _ _ fun i => ?_
  have h : insert i (predecessors π i) = agents π (Iic (π i)) := by
    ext j
    rw [mem_agents, mem_Iic, mem_insert]
    simp only [predecessors, mem_filter, mem_univ, true_and]
    rw [← π.injective.eq_iff, or_comm, ← le_iff_lt_or_eq]
  rw [h, Equiv.symm_apply_apply]

private lemma supply_bound {n : ℕ} (f : Finset (Fin n) → Fin n → ℝ)
    (hf : ∀ A, A.Nonempty → ∑ i ∈ A, f A i ≤ 1) (k : Fin n) :
    rankMean f k ≤ ((↑(k.val + 1) : ℝ))⁻¹ := by
  have hc : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by positivity
  have h := rank_sum f (Iic k) k (mem_Iic.mpr le_rfl)
  rw [Fin.card_Iic] at h
  have hb := h.trans_le (sum_le_sum fun π _ => hf _
    ⟨π.symm k, (mem_agents π _ _).mpr (by simp)⟩)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at hb
  rw [rankMean, ← one_div, div_le_div_iff₀ hc (by positivity), one_mul, mul_comm]
  exact hb

theorem solution {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (X : Finset (Fin n) → Allocation n m) (hX : IsWelfareSelection I X) :
    ∀ e, ∑ i, expectedTemporary X i e ≤ Real.log n + 1 := by
  intro e
  let f := fun A i => X A i e
  have hf : ∀ A, A.Nonempty → ∑ i ∈ A, f A i ≤ 1 :=
    fun A h => le_of_eq ((hX A h).1.2.2 e)
  apply (by_rank f).trans_le
  apply (sum_le_sum (s := univ) (fun k _ => supply_bound f hf k)).trans
  rw [Fin.sum_univ_eq_sum_range (fun k => ((↑(k + 1) : ℝ))⁻¹) n, add_comm]
  simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log n

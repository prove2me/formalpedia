-- Prove2me | solution 1 for ColorfulSteinitz.barany_lemma_2_1_ordering
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:42:49.964562+00:00
-- url     : https://prove2.me/submissions/d8248b62-a516-46cc-8308-be15de872789

import Mathlib

open Finset

namespace BL21

theorem sum_blocks {E : Type} [AddCommMonoid E] (g : ℕ → E) (m k : ℕ) :
    ∑ t ∈ range (m*k), g t = ∑ i ∈ range m, ∑ j ∈ range k, g (i*k + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [show (m+1)*k = m*k + k by ring, sum_range_add, ih, sum_range_succ]

theorem sum_fin_filter {E : Type} [AddCommMonoid E] (n m : ℕ) (hm : m ≤ n) (F : Fin n → E) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), F i =
      ∑ q ∈ range m, (if h : q < n then F ⟨q, h⟩ else 0) := by
  classical
  rw [sum_filter]
  have hr : range m = (range n).filter (fun q => q < m) := by
    ext q; simp only [mem_range, mem_filter]; omega
  rw [hr, sum_filter, ← Fin.sum_univ_eq_sum_range
    (fun q => if q < m then (if h : q < n then F ⟨q, h⟩ else 0) else 0) n]
  refine sum_congr rfl (fun i _ => ?_)
  simp [i.2]

end BL21

open BL21 in
theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L V : ℝ)
    (hseq : ∀ (N : ℕ) (w : Fin N → E), (∀ i, ‖w i‖ ≤ L) →
      ∃ ε : Fin N → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ m : ℕ, m ≤ N →
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < m), ε i • w i‖ ≤ V)
    (k p : ℕ) (b : Fin k → Fin p → E) (hb : ∀ j i, ‖b j i‖ ≤ L) :
    ∃ ε : Fin k → Fin p → ℝ, (∀ j i, ε j i = 1 ∨ ε j i = -1) ∧ ∀ m : ℕ, m ≤ p →
      ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin p => (i : ℕ) < m), ε j i • b j i‖ ≤ V := by
  classical
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    obtain ⟨ε0, -, hε0⟩ := hseq 0 (fun i => i.elim0) (fun i => i.elim0)
    have hV0 : 0 ≤ V := by simpa using hε0 0 le_rfl
    refine ⟨fun j => j.elim0, fun j => j.elim0, fun m _ => ?_⟩
    simpa using hV0
  have hlt : ∀ t : Fin (p * k), (t : ℕ) / k < p := fun t =>
    (Nat.div_lt_iff_lt_mul hk).mpr t.2
  set w : Fin (p * k) → E := fun t => b ⟨t % k, Nat.mod_lt _ hk⟩ ⟨t / k, hlt t⟩ with hw
  obtain ⟨ε', hε'1, hε'V⟩ := hseq (p * k) w (fun t => hb _ _)
  have hidx : ∀ (j : Fin k) (i : Fin p), (i : ℕ) * k + j < p * k := by
    intro j i
    have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.2)
    rw [Nat.succ_mul] at this
    omega
  set ε : Fin k → Fin p → ℝ := fun j i => ε' ⟨i * k + j, hidx j i⟩ with hε
  refine ⟨ε, fun j i => hε'1 _, fun m hm => ?_⟩
  set G : ℕ → E := fun t => if h : t < p * k then ε' ⟨t, h⟩ • w ⟨t, h⟩ else 0 with hG
  have hmk : m * k ≤ p * k := Nat.mul_le_mul_right k hm
  have hR : ∑ i ∈ Finset.univ.filter (fun i : Fin (p * k) => (i : ℕ) < m * k), ε' i • w i =
      ∑ i ∈ range m, ∑ j ∈ range k, G (i * k + j) := by
    rw [sum_fin_filter _ _ hmk, sum_blocks]
  have hL : ∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin p => (i : ℕ) < m), ε j i • b j i =
      ∑ i ∈ range m, ∑ j ∈ range k, G (i * k + j) := by
    have h1 : ∀ j : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin p => (i : ℕ) < m),
        ε j i • b j i = ∑ i ∈ range m, G (i * k + j) := by
      intro j
      rw [sum_fin_filter _ _ hm]
      refine sum_congr rfl (fun i hi => ?_)
      have hip : i < p := lt_of_lt_of_le (mem_range.mp hi) hm
      have hik : i * k + j < p * k := hidx j ⟨i, hip⟩
      rw [dif_pos hip, hG]
      simp only [dif_pos hik]
      have e1 : (i * k + (j : ℕ)) % k = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      have e2 : (i * k + (j : ℕ)) / k = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt j.2, zero_add]
      simp only [hε, hw]
      congr 2
      · exact Fin.ext e1.symm
      · exact Fin.ext e2.symm
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    exact Fin.sum_univ_eq_sum_range (fun j => G (i * k + j)) k
  rw [hL, ← hR]
  exact hε'V _ hmk

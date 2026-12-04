-- Prove2me | solution 1 for ReplicableDecisions.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:29:31.62197+00:00
-- url     : https://prove2.me/submissions/2fa380da-05ce-4381-948c-443bf3d22d0e

import Mathlib
import Definitions.hex_b0.hex_a2.Def_ReplicableDecisions_hellinger
import Definitions.hex_53.hex_c2.Def_ReplicableDecisions_IsMaxLikelihood

open ReplicableDecisions

namespace ReplicableDecisionsAux

theorem bc_def {α : Type} [Fintype α] (A B : α → ℝ) :
    FuchsVdGraaf.bhattacharyya A B = ∑ a, Real.sqrt (A a * B a) := rfl

theorem tv_le {α : Type} [Fintype α] (A B : α → ℝ) (hA0 : ∀ a, 0 ≤ A a) (hB0 : ∀ a, 0 ≤ B a)
    (hA1 : ∑ a, A a = 1) (hB1 : ∑ a, B a = 1) :
    tv A B ≤ Real.sqrt (2 * (1 - FuchsVdGraaf.bhattacharyya A B)) ∧
      0 ≤ FuchsVdGraaf.bhattacharyya A B ∧ FuchsVdGraaf.bhattacharyya A B ≤ 1 := by
  set bc := FuchsVdGraaf.bhattacharyya A B with hbc
  have hsq : ∀ a, Real.sqrt (A a * B a) = Real.sqrt (A a) * Real.sqrt (B a) := fun a =>
    Real.sqrt_mul (hA0 a) _
  have e1 : ∑ a, (Real.sqrt (A a) - Real.sqrt (B a)) ^ 2 = 2 - 2 * bc := by
    have : ∀ a, (Real.sqrt (A a) - Real.sqrt (B a)) ^ 2 =
        A a + B a - 2 * Real.sqrt (A a * B a) := fun a => by
      rw [hsq, sub_sq, Real.sq_sqrt (hA0 a), Real.sq_sqrt (hB0 a)]; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hA1, hB1,
      hbc, bc_def]
    ring
  have e2 : ∑ a, (Real.sqrt (A a) + Real.sqrt (B a)) ^ 2 = 2 + 2 * bc := by
    have : ∀ a, (Real.sqrt (A a) + Real.sqrt (B a)) ^ 2 =
        A a + B a + 2 * Real.sqrt (A a * B a) := fun a => by
      rw [hsq, add_sq, Real.sq_sqrt (hA0 a), Real.sq_sqrt (hB0 a)]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hA1, hB1, hbc, bc_def]
    ring
  have hbc0 : 0 ≤ bc := by
    rw [hbc, bc_def]
    exact Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _
  have hbc1 : bc ≤ 1 := by
    have : 0 ≤ ∑ a, (Real.sqrt (A a) - Real.sqrt (B a)) ^ 2 :=
      Finset.sum_nonneg fun a _ => sq_nonneg _
    rw [e1] at this
    linarith
  have habs : ∀ a, |A a - B a| =
      |Real.sqrt (A a) - Real.sqrt (B a)| * (Real.sqrt (A a) + Real.sqrt (B a)) := by
    intro a
    have : A a - B a = (Real.sqrt (A a) - Real.sqrt (B a)) *
        (Real.sqrt (A a) + Real.sqrt (B a)) := by
      have h1 := Real.mul_self_sqrt (hA0 a)
      have h2 := Real.mul_self_sqrt (hB0 a)
      nlinarith
    rw [this, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => |Real.sqrt (A a) - Real.sqrt (B a)|) (fun a => Real.sqrt (A a) + Real.sqrt (B a))
  simp only [sq_abs, e1, e2, ← habs] at hcs
  have hS0 : 0 ≤ ∑ a, |A a - B a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  refine ⟨?_, hbc0, hbc1⟩
  unfold tv
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem prod_sum {α : Type} [Fintype α] [DecidableEq α] (A : α → ℝ) (n : ℕ) :
    ∑ x : Fin n → α, ∏ j, A (x j) = (∑ a, A a) ^ n := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset α)) (fun _ a => A a)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp



theorem sqrt_prod {n : ℕ} (c : Fin n → ℝ) (hc : ∀ k, 0 ≤ c k) :
    Real.sqrt (∏ k, c k) = ∏ k, Real.sqrt (c k) := by
  have h0 : 0 ≤ ∏ k, Real.sqrt (c k) := Finset.prod_nonneg fun k _ => Real.sqrt_nonneg _
  rw [← Real.sqrt_sq h0, ← Finset.prod_pow]
  congr 1
  exact Finset.prod_congr rfl fun k _ => (Real.sq_sqrt (hc k)).symm

theorem bc_self {α : Type} [Fintype α] (A : α → ℝ) (hA0 : ∀ a, 0 ≤ A a) (hA1 : ∑ a, A a = 1) :
    hellinger A A = 0 := by
  unfold hellinger hellingerSq
  rw [bc_def]
  have : ∀ a, Real.sqrt (A a * A a) = A a := fun a => Real.sqrt_mul_self (hA0 a)
  simp only [this, hA1, sub_self, Real.sqrt_zero]

end ReplicableDecisionsAux

theorem solution {ι : Type*} {Z : Type} [Fintype ι] [Fintype Z] (E : Experiment ι Z) {n : ℕ}
    (mle : (Fin n → Z) → ι) (hmle : IsMaxLikelihood E mle) (i : ι) (hn : 1 ≤ n) {r : ℝ}
    (hr : 0 < r) :
    finProb (productLaw (E.P i) (n := n)) {x | r ≤ hellinger (E.P i) (E.P (mle x))} ≤
      ((Fintype.card ι : ℝ) - 1) * Real.exp (-(n : ℝ) * r ^ 2) := by
  classical
  open ReplicableDecisionsAux in
  have hP0 : ∀ j a, 0 ≤ E.P j a := fun j a => (E.mem_simplex j).1 a
  have hP1 : ∀ j, ∑ a, E.P j a = 1 := fun j => (E.mem_simplex j).2
  have hL0 : ∀ j (x : Fin n → Z), 0 ≤ productLaw (E.P j) x := fun j x =>
    Finset.prod_nonneg fun k _ => hP0 j (x k)
  obtain ⟨J, hJ⟩ : ∃ J : Finset ι, J = Finset.univ.filter
      (fun j => j ≠ i ∧ r ≤ hellinger (E.P i) (E.P j)) := ⟨_, rfl⟩
  have hpt : ∀ x : Fin n → Z,
      ({x | r ≤ hellinger (E.P i) (E.P (mle x))} : Set (Fin n → Z)).indicator
        (productLaw (E.P i)) x ≤
      ∑ j ∈ J, Real.sqrt (productLaw (E.P i) x * productLaw (E.P j) x) := by
    intro x
    by_cases hx : r ≤ hellinger (E.P i) (E.P (mle x))
    · rw [Set.indicator_of_mem (show x ∈ {x | r ≤ hellinger (E.P i) (E.P (mle x))} from hx)]
      have hne : mle x ≠ i := by
        intro h
        rw [h, bc_self _ (hP0 i) (hP1 i)] at hx
        linarith
      have hj : mle x ∈ J := by
        rw [hJ]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hx⟩
      calc productLaw (E.P i) x
          = Real.sqrt (productLaw (E.P i) x * productLaw (E.P i) x) :=
            (Real.sqrt_mul_self (hL0 i x)).symm
        _ ≤ Real.sqrt (productLaw (E.P i) x * productLaw (E.P (mle x)) x) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hmle x i) (hL0 i x))
        _ ≤ _ := Finset.single_le_sum
            (f := fun j => Real.sqrt (productLaw (E.P i) x * productLaw (E.P j) x))
            (fun _ _ => Real.sqrt_nonneg _) hj
    · rw [Set.indicator_of_notMem (show x ∉ {x | r ≤ hellinger (E.P i) (E.P (mle x))} from hx)]
      exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hbc : ∀ j, ∑ x : Fin n → Z, Real.sqrt (productLaw (E.P i) x * productLaw (E.P j) x) =
      FuchsVdGraaf.bhattacharyya (E.P i) (E.P j) ^ n := by
    intro j
    rw [bc_def, ← prod_sum (fun a => Real.sqrt (E.P i a * E.P j a)) n]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold productLaw
    rw [← Finset.prod_mul_distrib, sqrt_prod _ (fun k => mul_nonneg (hP0 i _) (hP0 j _))]
  have hexp : ∀ j ∈ J, FuchsVdGraaf.bhattacharyya (E.P i) (E.P j) ^ n ≤
      Real.exp (-(n : ℝ) * r ^ 2) := by
    intro j hj
    rw [hJ] at hj
    have hrj := (Finset.mem_filter.mp hj).2.2
    obtain ⟨-, hb0, hb1⟩ := tv_le (E.P i) (E.P j) (hP0 i) (hP0 j) (hP1 i) (hP1 j)
    have hsq : r ^ 2 ≤ 1 - FuchsVdGraaf.bhattacharyya (E.P i) (E.P j) := by
      unfold hellinger hellingerSq at hrj
      have h1 := Real.sq_sqrt (show 0 ≤ 1 - FuchsVdGraaf.bhattacharyya (E.P i) (E.P j) by linarith)
      nlinarith [Real.sqrt_nonneg (1 - FuchsVdGraaf.bhattacharyya (E.P i) (E.P j))]
    have hle : FuchsVdGraaf.bhattacharyya (E.P i) (E.P j) ≤ Real.exp (-r ^ 2) := by
      have := Real.add_one_le_exp (-r ^ 2)
      linarith
    calc FuchsVdGraaf.bhattacharyya (E.P i) (E.P j) ^ n ≤ Real.exp (-r ^ 2) ^ n :=
          pow_le_pow_left₀ hb0 hle n
      _ = Real.exp (-(n : ℝ) * r ^ 2) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hcard : (J.card : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
    have hsub : J ⊆ Finset.univ.erase i := by
      intro j hj
      rw [hJ] at hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.1, Finset.mem_univ _⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h1
    have h2 : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    have h3 : J.card + 1 ≤ Fintype.card ι := by omega
    have h4 : ((J.card + 1 : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith
  unfold finProb
  calc ∑ x : Fin n → Z, ({x | r ≤ hellinger (E.P i) (E.P (mle x))} : Set (Fin n → Z)).indicator
          (productLaw (E.P i)) x
      ≤ ∑ x : Fin n → Z, ∑ j ∈ J, Real.sqrt (productLaw (E.P i) x * productLaw (E.P j) x) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ j ∈ J, FuchsVdGraaf.bhattacharyya (E.P i) (E.P j) ^ n := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => hbc j
    _ ≤ ∑ j ∈ J, Real.exp (-(n : ℝ) * r ^ 2) := Finset.sum_le_sum hexp
    _ = (J.card : ℝ) * Real.exp (-(n : ℝ) * r ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

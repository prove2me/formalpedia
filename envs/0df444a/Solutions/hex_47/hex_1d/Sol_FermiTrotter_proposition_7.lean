-- Prove2me | solution 1 for FermiTrotter.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:02:47.186573+00:00
-- url     : https://prove2.me/submissions/2607c9fb-0460-495a-893e-f78db4b9fa93

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

open RealTsirelson

theorem p7_ann_apply {n : ℕ} (k : Fin n) (c c' : Fock n) :
    ann k c c' = if (∀ i, i ≠ k → c i = c' i) ∧ c k = 0 ∧ c' k = 1 then
      ∏ i ∈ Finset.univ.filter (fun i => i < k), (-1 : ℂ) ^ (c i).val else 0 := rfl

theorem p7_num_eq {n : ℕ} (l : Fin n) :
    num l = Matrix.diagonal fun c : Fock n => (((c l).val : ℕ) : ℂ) := by
  ext c c'
  simp only [num, cre, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (Function.update c l 0)]
  · rw [p7_ann_apply, p7_ann_apply]
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (c l) with h | h
    · simp [h]
    · by_cases hcc : c = c'
      · subst hcc
        have hu : ∀ i, i ≠ l → Function.update c l 0 i = c i := fun i hi =>
          Function.update_of_ne hi _ _
        rw [if_pos ⟨hu, Function.update_self _ _ _, h⟩, if_pos rfl, h]
        rw [star_prod, ← Finset.prod_mul_distrib]
        simp only [star_pow, star_neg, star_one, ← mul_pow, neg_one_mul, neg_neg, one_pow,
          Finset.prod_const_one, Fin.val_one, Nat.cast_one]
      · have : ¬ ((∀ i, i ≠ l → Function.update c l 0 i = c' i) ∧
            Function.update c l 0 l = 0 ∧ c' l = 1) := by
          rintro ⟨h1, -, h3⟩
          apply hcc
          funext i
          by_cases hi : i = l
          · subst hi; rw [h, h3]
          · rw [← h1 i hi, Function.update_of_ne hi]
        rw [if_neg this, mul_zero, if_neg hcc]
  · intro b _ hb
    rw [p7_ann_apply]
    have : ¬ ((∀ i, i ≠ l → b i = c i) ∧ b l = 0 ∧ c l = 1) := by
      rintro ⟨h1, h2, -⟩
      apply hb
      funext i
      by_cases hi : i = l
      · subst hi; rw [h2, Function.update_self]
      · rw [h1 i hi, Function.update_of_ne hi]
    simp [this]
  · simp

theorem p7_ann_num {n : ℕ} (k m : Fin n) :
    ann k * num m = num m * ann k + (if k = m then (1 : ℂ) else 0) • ann k := by
  rw [p7_num_eq]
  ext c c'
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, p7_ann_apply]
  split_ifs with h hkm
  · obtain ⟨-, h2, h3⟩ := h
    subst hkm
    rw [h2, h3]; simp
  · obtain ⟨h1, -, -⟩ := h
    rw [h1 m (Ne.symm hkm)]; ring
  · simp
  · simp

theorem p7_num_cre {n : ℕ} (l j : Fin n) :
    num l * cre j = cre j * num l + (if l = j then (1 : ℂ) else 0) • cre j := by
  have h := congrArg Matrix.conjTranspose (p7_ann_num j l)
  have hN : (num l)ᴴ = num l := by
    rw [num, Matrix.conjTranspose_mul, cre, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul, hN] at h
  rw [cre, h]
  by_cases hlj : l = j
  · subst hlj; simp
  · simp [hlj, Ne.symm hlj]

theorem p7_term {n : ℕ} (j k l m : Fin n) :
    cre j * ann k * (num l * num m) - num l * num m * (cre j * ann k) =
      (if k = m then (1 : ℂ) else 0) • (cre j * num l * ann k) +
      (if k = l then (1 : ℂ) else 0) • (cre j * num m * ann k) +
      ((if k = l then (1 : ℂ) else 0) * (if k = m then (1 : ℂ) else 0)) • (cre j * ann k) -
      (if m = j then (1 : ℂ) else 0) • (cre j * num l * ann k) -
      (if l = j then (1 : ℂ) else 0) • (cre j * num m * ann k) -
      ((if l = j then (1 : ℂ) else 0) * (if m = j then (1 : ℂ) else 0)) • (cre j * ann k) := by
  have e1 : ann k * (num l * num m) = num l * num m * ann k +
      (if k = m then (1 : ℂ) else 0) • (num l * ann k) +
      (if k = l then (1 : ℂ) else 0) • (num m * ann k) +
      ((if k = l then (1 : ℂ) else 0) * (if k = m then (1 : ℂ) else 0)) • ann k := by
    rw [← mul_assoc, p7_ann_num k l, add_mul, smul_mul_assoc, mul_assoc, p7_ann_num k m]
    simp only [mul_add, smul_add, mul_smul_comm, smul_smul, mul_assoc]
    abel
  have e2 : num l * num m * cre j = cre j * (num l * num m) +
      (if m = j then (1 : ℂ) else 0) • (cre j * num l) +
      (if l = j then (1 : ℂ) else 0) • (cre j * num m) +
      ((if l = j then (1 : ℂ) else 0) * (if m = j then (1 : ℂ) else 0)) • cre j := by
    rw [mul_assoc, p7_num_cre m j, mul_add, mul_smul_comm, ← mul_assoc, p7_num_cre l j]
    simp only [add_mul, smul_add, smul_mul_assoc, smul_smul, mul_assoc]
    rw [mul_comm (if l = j then (1 : ℂ) else 0)]
    abel
  rw [mul_assoc, e1, ← mul_assoc (num l * num m), e2]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  abel

theorem p7_swap {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → Op n) :
    ∑ l, ∑ m, ∑ j, ∑ k, f l m j k = ∑ j, ∑ k, ∑ l, ∑ m, f l m j k := by
  calc ∑ l, ∑ m, ∑ j, ∑ k, f l m j k = ∑ l, ∑ j, ∑ m, ∑ k, f l m j k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ k, ∑ m, f l m j k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ k, ∑ m, f l m j k := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ l, ∑ m, f l m j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem p7_lhs {n : ℕ} (τ ν : Matrix (Fin n) (Fin n) ℂ) :
    comm (kinetic τ) (interaction ν) = ∑ j, ∑ k, ∑ l, ∑ m, (τ j k * ν l m) •
      (cre j * ann k * (num l * num m) - num l * num m * (cre j * ann k)) := by
  simp only [comm, kinetic, interaction, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    smul_sub, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) (p7_swap _) ?_
  simp only [mul_comm (ν _ _)]

end FermiTrotter

theorem solution (n : ℕ) (τ ν : Matrix (Fin n) (Fin n) ℂ) :
    FermiTrotter.comm (FermiTrotter.kinetic τ) (FermiTrotter.interaction ν) =
      (∑ j, ∑ k, ∑ m, (τ j k * ν k m) • (FermiTrotter.cre j * FermiTrotter.num m * FermiTrotter.ann k)) +
      (∑ j, ∑ k, (τ j k * ν k k) • (FermiTrotter.cre j * FermiTrotter.ann k)) +
      (∑ j, ∑ k, ∑ l, (τ j k * ν l k) • (FermiTrotter.cre j * FermiTrotter.num l * FermiTrotter.ann k)) -
      (∑ j, ∑ k, ∑ m, (τ j k * ν j m) • (FermiTrotter.cre j * FermiTrotter.num m * FermiTrotter.ann k)) -
      (∑ j, ∑ k, (τ j k * ν j j) • (FermiTrotter.cre j * FermiTrotter.ann k)) -
      (∑ j, ∑ k, ∑ l, (τ j k * ν l j) • (FermiTrotter.cre j * FermiTrotter.num l * FermiTrotter.ann k)) := by
  open FermiTrotter in
  rw [p7_lhs]
  simp only [p7_term, smul_sub, smul_add, smul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  abel

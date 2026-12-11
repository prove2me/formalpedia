-- Prove2me | solution 1 for Suzuki2026.nm2_projector
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:14:20.188332+00:00
-- url     : https://prove2.me/submissions/8274ef4a-73bd-4ea4-899d-c75272b4e2aa

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Theorems.hex_37.hex_cf.Thm_Suzuki2026_clifford_relations
import Mathlib

open Matrix

namespace SuzukiAuxN
open Suzuki2026

variable {n : ℕ}

/-- A real linear combination of the Clifford generators. -/
noncomputable def lin (a : Fin n → ℝ) : Matrix (Bits n) (Bits n) ℂ :=
  ∑ i, ((a i : ℝ) : ℂ) • T i

theorem lin_anti (a b : Fin n → ℝ) :
    lin a * lin b + lin b * lin a =
      ((2 * ∑ i, a i * b i : ℝ) : ℂ) • (1 : Matrix (Bits n) (Bits n) ℂ) := by
  unfold lin
  have e1 : (∑ i, ((a i : ℝ) : ℂ) • T i) * (∑ j, ((b j : ℝ) : ℂ) • T j) =
      ∑ i, ∑ j, ((a i : ℝ) : ℂ) • T i * ((b j : ℝ) : ℂ) • T j := by
    rw [Finset.sum_mul_sum]
  have e2 : (∑ j, ((b j : ℝ) : ℂ) • T j) * (∑ i, ((a i : ℝ) : ℂ) • T i) =
      ∑ i, ∑ j, ((b j : ℝ) : ℂ) • T j * ((a i : ℝ) : ℂ) • T i := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  have key : ∀ i j : Fin n,
      ((a i : ℝ) : ℂ) • T i * ((b j : ℝ) : ℂ) • T j + ((b j : ℝ) : ℂ) • T j * ((a i : ℝ) : ℂ) • T i =
        (((a i : ℝ) : ℂ) * ((b j : ℝ) : ℂ)) •
          (if i = j then (2:ℂ) • (1 : Matrix (Bits n) (Bits n) ℂ) else 0) := by
    intro i j
    rw [← (clifford_relations i j).2, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, smul_smul, smul_add, mul_comm ((b j : ℝ) : ℂ)]
  rw [e1, e2, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, key]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros; ring

theorem lin_sq (a : Fin n → ℝ) :
    lin a * lin a = ((∑ i, a i * a i : ℝ) : ℂ) • (1 : Matrix (Bits n) (Bits n) ℂ) := by
  have h := lin_anti a a
  rw [← two_smul ℂ] at h
  apply smul_right_injective _ (two_ne_zero (α := ℂ))
  show (2:ℂ) • (lin a * lin a) = (2:ℂ) • (((∑ i, a i * a i : ℝ) : ℂ) • (1 : Matrix (Bits n) (Bits n) ℂ))
  rw [h, smul_smul]
  congr 1
  push_cast; ring

theorem lin_herm (a : Fin n → ℝ) : (lin a)ᴴ = lin a := by
  unfold lin
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_smul, (clifford_relations i i).1.eq]
  congr 1
  simp

theorem C_flip (i : Fin n) (x : Bits n) :
    ((-1 : ℂ) ^ (Finset.univ.filter (fun k : Fin n => Suzuki2026.flip x i k = true)).card) =
      - ((-1 : ℂ) ^ (Finset.univ.filter (fun k : Fin n => x k = true)).card) := by
  cases hx : x i
  · have hset : (Finset.univ.filter (fun k : Fin n => Suzuki2026.flip x i k = true)) =
        insert i (Finset.univ.filter (fun k : Fin n => x k = true)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hk : k = i
      · subst hk; simp [Suzuki2026.flip, hx]
      · simp [Suzuki2026.flip, hk]
    rw [hset, Finset.card_insert_of_notMem (by simp [hx]), pow_succ]
    ring
  · have hset : (Finset.univ.filter (fun k : Fin n => x k = true)) =
        insert i (Finset.univ.filter (fun k : Fin n => Suzuki2026.flip x i k = true)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hk : k = i
      · subst hk; simp [hx]
      · simp [Suzuki2026.flip, hk]
    rw [hset, Finset.card_insert_of_notMem (by simp [Suzuki2026.flip, hx]), pow_succ]
    ring

theorem C_mul_T (i : Fin n) : Suzuki2026.C n * T i = -(T i * Suzuki2026.C n) := by
  ext y x
  simp only [Suzuki2026.C, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
  show _ * (if y = Suzuki2026.flip x i then eta i x else 0) =
    -((if y = Suzuki2026.flip x i then eta i x else 0) * _)
  split_ifs with h
  · rw [h, C_flip]; ring
  · ring

theorem C_mul_C : Suzuki2026.C n * Suzuki2026.C n = 1 := by
  unfold Suzuki2026.C
  rw [Matrix.diagonal_mul_diagonal]
  have : (fun x : Bits n =>
      (-1 : ℂ) ^ (Finset.univ.filter (fun k : Fin n => x k = true)).card *
        (-1 : ℂ) ^ (Finset.univ.filter (fun k : Fin n => x k = true)).card) = fun _ => (1:ℂ) := by
    funext x
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [this, Matrix.diagonal_one]

theorem C_herm : (Suzuki2026.C n)ᴴ = Suzuki2026.C n := by
  unfold Suzuki2026.C
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp

theorem C_mul_lin (a : Fin n → ℝ) : Suzuki2026.C n * lin a = -(lin a * Suzuki2026.C n) := by
  unfold lin
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul, C_mul_T, Matrix.smul_mul, smul_neg]

theorem angle_sums (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : AngleCond θ) :
    ∑ i, (Real.sqrt (2 / n) * Real.cos (θ i)) * (Real.sqrt (2 / n) * Real.cos (θ i)) = 1 ∧
    ∑ i, (Real.sqrt (2 / n) * Real.sin (θ i)) * (Real.sqrt (2 / n) * Real.sin (θ i)) = 1 ∧
    ∑ i, (Real.sqrt (2 / n) * Real.cos (θ i)) * (Real.sqrt (2 / n) * Real.sin (θ i)) = 0 := by
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt (2 / n) * Real.sqrt (2 / n) = 2 / n := Real.mul_self_sqrt (by positivity)
  unfold AngleCond at hθ
  have harg : ∀ i, (2 * (θ i : ℂ) * Complex.I) = ((2 * θ i : ℝ) : ℂ) * Complex.I := by
    intro i; push_cast; ring
  have hre : ∑ i, Real.cos (2 * θ i) = 0 := by
    have h := congrArg Complex.re hθ
    simp only [Complex.re_sum, Complex.zero_re] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have him : ∑ i, Real.sin (2 * θ i) = 0 := by
    have h := congrArg Complex.im hθ
    simp only [Complex.im_sum, Complex.zero_im] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [harg, Complex.exp_ofReal_mul_I_im]
  have hc2 : ∑ i, Real.cos (θ i) ^ 2 = n / 2 := by
    have h : ∀ i, Real.cos (θ i) ^ 2 = 1 / 2 + Real.cos (2 * θ i) / 2 := fun i => Real.cos_sq (θ i)
    have hsum : ∑ i : Fin n, Real.cos (2 * θ i) / 2 = 0 := by rw [← Finset.sum_div, hre, zero_div]
    simp_rw [h]
    rw [Finset.sum_add_distrib, hsum, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hs2 : ∑ i, Real.sin (θ i) ^ 2 = n / 2 := by
    have h : ∀ i, Real.sin (θ i) ^ 2 = 1 - Real.cos (θ i) ^ 2 := fun i => Real.sin_sq (θ i)
    simp_rw [h]
    rw [Finset.sum_sub_distrib, hc2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsc : ∑ i, Real.cos (θ i) * Real.sin (θ i) = 0 := by
    have h : ∀ i, Real.cos (θ i) * Real.sin (θ i) = Real.sin (2 * θ i) / 2 := fun i => by
      rw [Real.sin_two_mul]; ring
    simp_rw [h]
    rw [← Finset.sum_div, him]
    simp
  refine ⟨?_, ?_, ?_⟩
  · have h : ∀ i, (Real.sqrt (2 / n) * Real.cos (θ i)) * (Real.sqrt (2 / n) * Real.cos (θ i)) =
        (2 / n) * Real.cos (θ i) ^ 2 := fun i => by
      linear_combination (Real.cos (θ i) ^ 2) * hs
    simp_rw [h]
    rw [← Finset.mul_sum, hc2]
    field_simp
  · have h : ∀ i, (Real.sqrt (2 / n) * Real.sin (θ i)) * (Real.sqrt (2 / n) * Real.sin (θ i)) =
        (2 / n) * Real.sin (θ i) ^ 2 := fun i => by
      linear_combination (Real.sin (θ i) ^ 2) * hs
    simp_rw [h]
    rw [← Finset.mul_sum, hs2]
    field_simp
  · have h : ∀ i, (Real.sqrt (2 / n) * Real.cos (θ i)) * (Real.sqrt (2 / n) * Real.sin (θ i)) =
        (2 / n) * (Real.cos (θ i) * Real.sin (θ i)) := fun i => by
      linear_combination (Real.cos (θ i) * Real.sin (θ i)) * hs
    simp_rw [h]
    rw [← Finset.mul_sum, hsc, mul_zero]

end SuzukiAuxN

open Suzuki2026

theorem solution {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : AngleCond θ) :
    L1 θ * L1 θ = 1 ∧ Q2 θ * Q2 θ = 1 ∧ L1 θ * Q2 θ = Q2 θ * L1 θ ∧
      Ptheta θ * Ptheta θ = Ptheta θ ∧ (Ptheta θ).IsHermitian := by
  obtain ⟨hcc, hss, hcs⟩ := SuzukiAuxN.angle_sums hn θ hθ
  have hL1 : L1 θ = SuzukiAuxN.lin (fun i => Real.sqrt (2 / n) * Real.cos (θ i)) := rfl
  have hL2 : L2 θ = SuzukiAuxN.lin (fun i => Real.sqrt (2 / n) * Real.sin (θ i)) := rfl
  have h11 : L1 θ * L1 θ = 1 := by
    rw [hL1, SuzukiAuxN.lin_sq, hcc]; simp
  have h22 : L2 θ * L2 θ = 1 := by
    rw [hL2, SuzukiAuxN.lin_sq, hss]; simp
  have h12 : L2 θ * L1 θ = -(L1 θ * L2 θ) := by
    have h := SuzukiAuxN.lin_anti (fun i => Real.sqrt (2 / n) * Real.cos (θ i))
      (fun i => Real.sqrt (2 / n) * Real.sin (θ i))
    rw [hcs] at h
    simp only [mul_zero, Complex.ofReal_zero, zero_smul] at h
    rw [hL1, hL2]
    exact eq_neg_of_add_eq_zero_right h
  have hCL1 : Suzuki2026.C n * L1 θ = -(L1 θ * Suzuki2026.C n) := by
    rw [hL1]; exact SuzukiAuxN.C_mul_lin _
  have hCL2 : Suzuki2026.C n * L2 θ = -(L2 θ * Suzuki2026.C n) := by
    rw [hL2]; exact SuzukiAuxN.C_mul_lin _
  have hCC : Suzuki2026.C n * Suzuki2026.C n = 1 := SuzukiAuxN.C_mul_C
  have hQQ : Q2 θ * Q2 θ = 1 := by
    unfold Q2
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
    have h : L2 θ * Suzuki2026.C n * (L2 θ * Suzuki2026.C n) = -1 := by
      calc L2 θ * Suzuki2026.C n * (L2 θ * Suzuki2026.C n)
          = L2 θ * (Suzuki2026.C n * L2 θ) * Suzuki2026.C n := by simp only [Matrix.mul_assoc]
        _ = -(L2 θ * L2 θ * (Suzuki2026.C n * Suzuki2026.C n)) := by
            rw [hCL2]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -1 := by rw [h22, hCC, Matrix.one_mul]
    rw [h]; simp
  have hcomm : L1 θ * Q2 θ = Q2 θ * L1 θ := by
    unfold Q2
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc L1 θ * (L2 θ * Suzuki2026.C n) = (L1 θ * L2 θ) * Suzuki2026.C n := by
          rw [Matrix.mul_assoc]
      _ = L2 θ * (Suzuki2026.C n * L1 θ) := by
          rw [hCL1, Matrix.mul_neg, ← Matrix.mul_assoc, h12, Matrix.neg_mul, neg_neg]
      _ = L2 θ * Suzuki2026.C n * L1 θ := by rw [Matrix.mul_assoc]
  have hA : (1 + L1 θ) * (1 + L1 θ) = (2:ℂ) • (1 + L1 θ) := by
    rw [mul_add, add_mul, add_mul, h11, one_mul, mul_one, one_mul, two_smul]; abel
  have hB : (1 + Q2 θ) * (1 + Q2 θ) = (2:ℂ) • (1 + Q2 θ) := by
    rw [mul_add, add_mul, add_mul, hQQ, one_mul, mul_one, one_mul, two_smul]; abel
  have hAB : (1 + L1 θ) * (1 + Q2 θ) = (1 + Q2 θ) * (1 + L1 θ) := by
    rw [mul_add, add_mul, add_mul, mul_add, add_mul, add_mul, hcomm]
    simp only [one_mul, mul_one]
    abel
  have hPP : Ptheta θ * Ptheta θ = Ptheta θ := by
    unfold Ptheta
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h : (1 + L1 θ) * (1 + Q2 θ) * ((1 + L1 θ) * (1 + Q2 θ)) =
        (4:ℂ) • ((1 + L1 θ) * (1 + Q2 θ)) := by
      calc (1 + L1 θ) * (1 + Q2 θ) * ((1 + L1 θ) * (1 + Q2 θ))
          = (1 + L1 θ) * ((1 + Q2 θ) * (1 + L1 θ)) * (1 + Q2 θ) := by
            simp only [Matrix.mul_assoc]
        _ = ((1 + L1 θ) * (1 + L1 θ)) * ((1 + Q2 θ) * (1 + Q2 θ)) := by
            rw [← hAB]; simp only [Matrix.mul_assoc]
        _ = (4:ℂ) • ((1 + L1 θ) * (1 + Q2 θ)) := by
            rw [hA, hB, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [h, smul_smul]; norm_num
  have hL1h : (L1 θ)ᴴ = L1 θ := by rw [hL1]; exact SuzukiAuxN.lin_herm _
  have hL2h : (L2 θ)ᴴ = L2 θ := by rw [hL2]; exact SuzukiAuxN.lin_herm _
  have hQh : (Q2 θ)ᴴ = Q2 θ := by
    unfold Q2
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hL2h, SuzukiAuxN.C_herm, hCL2]
    simp
  have hPh : (Ptheta θ).IsHermitian := by
    unfold Ptheta Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, hL1h, hQh, ← hAB]
    congr 1
    simp
  exact ⟨h11, hQQ, hcomm, hPP, hPh⟩

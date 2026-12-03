-- Prove2me | solution 1 for DataDepProb.Discrete.fact_4_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:35:24.608974+00:00
-- url     : https://prove2.me/submissions/7ee613cc-81c6-4348-85a6-21caa3ebe439

import Mathlib
import Definitions.hex_a9.hex_81.Def_DataDepProb_Discrete_Simplex

open DataDepProb.Discrete

namespace Fact47Aux

/-- Unnormalized centered count `Z_s(x) = ∑_i (1{s_i = x} − D x)`. -/
noncomputable def Z {m d : ℕ} (D : Fin d → ℝ) (s : Fin m → Fin d) (x : Fin d) : ℝ :=
  ∑ i, ((if s i = x then 1 else 0) - D x)

noncomputable def A {m d : ℕ} (D : Fin d → ℝ) (s : Fin m → Fin d) : ℝ :=
  ∑ x, Z D s x ^ 2

lemma Z_cons {m d : ℕ} (D : Fin d → ℝ) (y : Fin d) (s : Fin m → Fin d) (x : Fin d) :
    Z D (Fin.cons y s : Fin (m + 1) → Fin d) x = ((if y = x then 1 else 0) - D x) + Z D s x := by
  simp only [Z, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma A_cons {m d : ℕ} (D : Fin d → ℝ) (y : Fin d) (s : Fin m → Fin d) :
    A D (Fin.cons y s : Fin (m + 1) → Fin d) =
      A D s + 2 * (Z D s y - ∑ x, D x * Z D s x) + (1 - 2 * D y + ∑ x, D x ^ 2) := by
  have h : ∀ x, Z D (Fin.cons y s : Fin (m + 1) → Fin d) x ^ 2 =
      Z D s x ^ 2 - 2 * (D x * Z D s x) + D x ^ 2 +
        (if y = x then 2 * Z D s x + 1 - 2 * D x else 0) := by
    intro x
    rw [Z_cons]
    split_ifs <;> ring
  unfold A
  rw [Finset.sum_congr rfl (fun x _ => h x)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ← Finset.mul_sum]
  ring

lemma sum_cons {m d : ℕ} (D : Fin d → ℝ) (g : (Fin (m + 1) → Fin d) → ℝ) :
    ∑ s : Fin (m + 1) → Fin d, sampleProb D s * g s =
      ∑ s : Fin m → Fin d, sampleProb D s *
        ∑ y, D y * g (Fin.cons y s : Fin (m + 1) → Fin d) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin d)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [show (Fin.consEquiv (fun _ : Fin (m + 1) => Fin d)) (y, s) = Fin.cons y s from rfl]
  simp only [sampleProb, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- The pointwise one-step bound for the fourth moment. -/
lemma step4 {d : ℕ} (D : Fin d → ℝ) (hD : D ∈ simplex d) (z : Fin d → ℝ) :
    ∑ y, D y * (∑ x, z x ^ 2 + 2 * (z y - ∑ x, D x * z x) + (1 - 2 * D y + ∑ x, D x ^ 2)) ^ 2
      ≤ (∑ x, z x ^ 2) ^ 2 + 6 * ∑ x, z x ^ 2 + 2 +
        8 * (∑ x, D x ^ 2) * (∑ x, D x * z x) - 8 * ∑ x, D x ^ 2 * z x := by
  obtain ⟨hD0, hD1⟩ := hD
  set a := ∑ x, z x ^ 2
  set t := ∑ x, D x * z x
  set q := ∑ x, D x ^ 2
  set p := ∑ x, D x * z x ^ 2
  set r := ∑ x, D x ^ 2 * z x
  set w := ∑ x, D x ^ 3
  have hle1 : ∀ x, D x ≤ 1 := fun x => hD1 ▸ Finset.single_le_sum (fun y _ => hD0 y)
    (Finset.mem_univ x)
  have hexp : ∑ y, D y * (a + 2 * (z y - t) + (1 - 2 * D y + q)) ^ 2 =
      (a - 2 * t + 1 + q) ^ 2 * ∑ y, D y + 4 * (a - 2 * t + 1 + q) * t
        - 4 * (a - 2 * t + 1 + q) * q + 4 * p - 8 * r + 4 * w := by
    have : ∀ y, D y * (a + 2 * (z y - t) + (1 - 2 * D y + q)) ^ 2 =
        (a - 2 * t + 1 + q) ^ 2 * D y + 4 * (a - 2 * t + 1 + q) * (D y * z y)
          - 4 * (a - 2 * t + 1 + q) * D y ^ 2 + 4 * (D y * z y ^ 2) - 8 * (D y ^ 2 * z y)
          + 4 * D y ^ 3 := fun y => by ring
    rw [Finset.sum_congr rfl (fun y _ => this y)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [hexp, hD1]
  have ha : 0 ≤ a := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hq : 0 ≤ q := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hpa : p ≤ a := Finset.sum_le_sum (fun x _ => by
    nlinarith [hle1 x, sq_nonneg (z x)])
  have hwq : w ≤ q := Finset.sum_le_sum (fun x _ => by
    nlinarith [hle1 x, hD0 x, sq_nonneg (D x)])
  nlinarith [mul_nonneg hq ha, sq_nonneg t, sq_nonneg (q - 1 / 3)]

lemma step2 {d : ℕ} (D : Fin d → ℝ) (hD : D ∈ simplex d) (z : Fin d → ℝ) :
    ∑ y, D y * (∑ x, z x ^ 2 + 2 * (z y - ∑ x, D x * z x) + (1 - 2 * D y + ∑ x, D x ^ 2))
      ≤ ∑ x, z x ^ 2 + 1 := by
  obtain ⟨hD0, hD1⟩ := hD
  have : ∀ y, D y * (∑ x, z x ^ 2 + 2 * (z y - ∑ x, D x * z x) + (1 - 2 * D y + ∑ x, D x ^ 2))
      = (∑ x, z x ^ 2 - 2 * ∑ x, D x * z x + 1 + ∑ x, D x ^ 2) * D y + 2 * (D y * z y)
        - 2 * D y ^ 2 := fun y => by ring
  rw [Finset.sum_congr rfl (fun y _ => this y)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hD1]
  have hq : 0 ≤ ∑ x, D x ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  linarith

lemma moments {d : ℕ} (D : Fin d → ℝ) (hD : D ∈ simplex d) (m : ℕ) :
    ∑ s : Fin m → Fin d, sampleProb D s = 1 ∧
    (∀ x, ∑ s : Fin m → Fin d, sampleProb D s * Z D s x = 0) ∧
    ∑ s : Fin m → Fin d, sampleProb D s * A D s ≤ m ∧
    ∑ s : Fin m → Fin d, sampleProb D s * A D s ^ 2 ≤ 3 * (m : ℝ) ^ 2 - m := by
  induction m with
  | zero => simp [sampleProb, A, Z]
  | succ m ih =>
    obtain ⟨h1, hZ, hA, hA2⟩ := ih
    have hP : ∀ s : Fin m → Fin d, 0 ≤ sampleProb D s :=
      fun s => Finset.prod_nonneg (fun i _ => hD.1 _)
    -- `E t = 0` and `E r = 0` for linear statistics of `Z`
    have hlin : ∀ c : Fin d → ℝ,
        ∑ s : Fin m → Fin d, sampleProb D s * ∑ x, c x * Z D s x = 0 := by
      intro c
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      have := hZ x
      calc ∑ s : Fin m → Fin d, sampleProb D s * (c x * Z D s x)
          = c x * ∑ s : Fin m → Fin d, sampleProb D s * Z D s x := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => by ring)
        _ = 0 := by rw [this, mul_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := sum_cons (m := m) D (fun _ => (1 : ℝ))
      simp only [mul_one, hD.2] at this
      rw [this, h1]
    · intro x
      rw [sum_cons]
      have : ∀ s : Fin m → Fin d,
          ∑ y, D y * Z D (Fin.cons y s : Fin (m + 1) → Fin d) x = Z D s x := by
        intro s
        simp only [Z_cons, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          ← Finset.sum_mul, hD.2]
        ring
      simp only [this, hZ x]
    · rw [sum_cons]
      calc ∑ s : Fin m → Fin d, sampleProb D s *
            ∑ y, D y * A D (Fin.cons y s : Fin (m + 1) → Fin d)
          ≤ ∑ s : Fin m → Fin d, sampleProb D s * (A D s + 1) := by
            refine Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (hP s))
            simp only [A_cons]
            exact step2 D hD (Z D s)
        _ = ∑ s : Fin m → Fin d, sampleProb D s * A D s + 1 := by
            simp only [mul_add, mul_one, Finset.sum_add_distrib, h1]
        _ ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    · rw [sum_cons]
      calc ∑ s : Fin m → Fin d, sampleProb D s *
            ∑ y, D y * A D (Fin.cons y s : Fin (m + 1) → Fin d) ^ 2
          ≤ ∑ s : Fin m → Fin d, sampleProb D s *
              (A D s ^ 2 + 6 * A D s + 2 + (8 * ∑ x, D x ^ 2) * ∑ x, D x * Z D s x
                - 8 * ∑ x, D x ^ 2 * Z D s x) := by
            refine Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (hP s))
            simp only [A_cons]
            have := step4 D hD (Z D s)
            unfold A
            linarith
        _ = ∑ s : Fin m → Fin d, sampleProb D s * A D s ^ 2
              + 6 * ∑ s : Fin m → Fin d, sampleProb D s * A D s + 2
              + (8 * ∑ x, D x ^ 2) *
                  ∑ s : Fin m → Fin d, sampleProb D s * ∑ x, D x * Z D s x
              - 8 * ∑ s : Fin m → Fin d, sampleProb D s * ∑ x, D x ^ 2 * Z D s x := by
            have : ∀ s : Fin m → Fin d, sampleProb D s *
                (A D s ^ 2 + 6 * A D s + 2 + (8 * ∑ x, D x ^ 2) * ∑ x, D x * Z D s x
                  - 8 * ∑ x, D x ^ 2 * Z D s x) =
                sampleProb D s * A D s ^ 2 + 6 * (sampleProb D s * A D s) + 2 * sampleProb D s
                  + (8 * ∑ x, D x ^ 2) * (sampleProb D s * ∑ x, D x * Z D s x)
                  - 8 * (sampleProb D s * ∑ x, D x ^ 2 * Z D s x) := fun s => by ring
            rw [Finset.sum_congr rfl (fun s _ => this s)]
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
            ring
        _ ≤ 3 * ((m + 1 : ℕ) : ℝ) ^ 2 - ((m + 1 : ℕ) : ℝ) := by
            rw [hlin, hlin]; push_cast; nlinarith

end Fact47Aux

open Fact47Aux in
theorem solution {m d : ℕ} (hm : 1 ≤ m) (D : Fin d → ℝ) (hD : D ∈ simplex d) :
    ∑ s : Fin m → Fin d, sampleProb D s * (∑ x, (empirical s x - D x) ^ 2) ^ 2
      ≤ 3 / (m : ℝ) ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hemp : ∀ (s : Fin m → Fin d) x, empirical s x - D x = Z D s x / m := by
    intro s x
    simp only [empirical, Z, Finset.card_filter, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hsum : ∀ s : Fin m → Fin d,
      (∑ x, (empirical s x - D x) ^ 2) ^ 2 = A D s ^ 2 / (m : ℝ) ^ 4 := by
    intro s
    simp only [hemp, div_pow, ← Finset.sum_div, A]
    ring
  simp only [hsum, mul_div_assoc', ← Finset.sum_div]
  obtain ⟨-, -, -, h4⟩ := moments D hD m
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hm0 2]

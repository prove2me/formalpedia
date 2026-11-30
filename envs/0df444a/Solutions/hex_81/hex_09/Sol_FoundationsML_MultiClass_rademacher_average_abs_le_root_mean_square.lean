-- Prove2me | solution 1 for FoundationsML.MultiClass.rademacher_average_abs_le_root_mean_square
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:21:11.058191+00:00
-- url     : https://prove2.me/submissions/fdf755e4-5569-4808-9d42-2828069c9902

import Mathlib


namespace KPKAux

lemma sg_sq {m : ℕ} (σ : Fin m → Bool) (i : Fin m) :
    (if σ i then (1 : ℝ) else -1) * (if σ i then (1 : ℝ) else -1) = 1 := by
  split_ifs <;> norm_num

lemma sum_sg_mul {m : ℕ} (i j : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)
      = if i = j then (2 : ℝ) ^ m else 0 := by
  split_ifs with h
  · subst h
    simp only [sg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  · set f : (Fin m → Bool) → (Fin m → Bool) := fun σ => Function.update σ i (!(σ i)) with hfdef
    have hf : Function.Involutive f := by
      intro σ; funext k
      by_cases hk : k = i
      · subst hk; simp [hfdef]
      · simp [hfdef, Function.update_of_ne hk]
    have key : ∑ σ : Fin m → Bool,
        (if f σ i then (1 : ℝ) else -1) * (if f σ j then (1 : ℝ) else -1)
        = ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1) :=
      Fintype.sum_bijective f hf.bijective _ _ (fun _ => rfl)
    have hneg : ∀ σ : Fin m → Bool,
        (if f σ i then (1 : ℝ) else -1) * (if f σ j then (1 : ℝ) else -1)
          = -((if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)) := by
      intro σ
      have h1 : f σ i = !(σ i) := by simp [hfdef]
      have h2 : f σ j = σ j := by simp [hfdef, Function.update_of_ne (Ne.symm h)]
      rw [h1, h2]
      cases σ i <;> cases σ j <;> norm_num
    rw [Finset.sum_congr rfl (fun σ _ => hneg σ), Finset.sum_neg_distrib] at key
    linarith

lemma sum_sq (m : ℕ) (a : Fin m → ℝ) :
    ∑ σ : Fin m → Bool, (∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * a i) ^ 2 =
      (2 : ℝ) ^ m * ∑ i, a i ^ 2 := by
  have : ∀ σ : Fin m → Bool, (∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * a i) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, ((if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)) *
        (a i * a j) := by
    intro σ; rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
  simp_rw [this]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Fin m → Bool), ← Finset.sum_mul, sum_sg_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]

end KPKAux

open KPKAux

theorem solution (m : ℕ) (hm : 0 < m) (a : Fin m → ℝ) :
    (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
        |(1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * a i| ≤
      1 / Real.sqrt m * Real.sqrt ((1 / (m : ℝ)) * ∑ i, a i ^ 2) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  set T : (Fin m → Bool) → ℝ := fun σ => ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * a i with hT
  have hcard : ((Finset.univ : Finset (Fin m → Bool)).card : ℝ) = (2 : ℝ) ^ m := by
    simp [Finset.card_univ, Fintype.card_fun]
  have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m → Bool)))
    (f := fun σ => |T σ|)
  simp only [sq_abs] at hCS
  rw [hcard, hT, sum_sq] at hCS
  have hb : (∑ σ : Fin m → Bool, |T σ|) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 * ∑ i, a i ^ 2 := by
    rw [hT]; nlinarith [hCS]
  have hsum : ∑ σ : Fin m → Bool, |T σ| ≤ (2 : ℝ) ^ m * Real.sqrt (∑ i, a i ^ 2) := by
    have := Real.abs_le_sqrt hb
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at this
    exact (le_abs_self _).trans this
  have e1 : ∀ σ : Fin m → Bool,
      |(1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * a i| = 1 / m * |T σ| := by
    intro σ; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / m)]
  simp_rw [e1]
  rw [← Finset.mul_sum]
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hmpos
  have e2 : 1 / Real.sqrt m * Real.sqrt ((1 / (m : ℝ)) * ∑ i, a i ^ 2) =
      1 / m * Real.sqrt (∑ i, a i ^ 2) := by
    have h2 : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hmpos.le
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div' _ hmpos.le, Real.sqrt_one, ← mul_assoc,
      div_mul_div_comm, one_mul, h2]
  rw [e2]
  calc 1 / (2 : ℝ) ^ m * (1 / m * ∑ σ : Fin m → Bool, |T σ|)
      ≤ 1 / (2 : ℝ) ^ m * (1 / m * ((2 : ℝ) ^ m * Real.sqrt (∑ i, a i ^ 2))) := by
        gcongr
    _ = 1 / m * Real.sqrt (∑ i, a i ^ 2) := by field_simp

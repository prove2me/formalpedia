-- Prove2me | solution 2 for FoundationsML.MultiClass.crammer_singer_lagrangian_dual
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:59:00.695004+00:00
-- url     : https://prove2.me/submissions/9dae7566-c930-44a1-a3e6-73eedf4b010e

import Mathlib

open Finset in
theorem solution {m n k : ℕ} (β : ℝ) (hβ : 0 < β) (x : Fin m → Fin n → ℝ) (y : Fin m → Fin k)
    (η : Fin m → Fin k → ℝ) (hη1 : ∀ i, ∑ r, η i r = 1) :
    let δ : Fin m → Fin k → ℝ := fun i r => if y i = r then 1 else 0
    let L : (Fin k → Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun M ξ =>
      β / 2 * ∑ r, ∑ a, M r a ^ 2 + ∑ i, ξ i +
        ∑ i, ∑ r, η i r * (∑ a, M r a * x i a - ∑ a, M (y i) a * x i a - δ i r + 1 - ξ i)
    let Mη : Fin k → Fin n → ℝ := fun r a => β⁻¹ * ∑ i, (δ i r - η i r) * x i a
    let Q : ℝ := -(1 / (2 * β)) * ∑ i, ∑ j, (∑ a, x i a * x j a) *
        ∑ r, (δ i r - η i r) * (δ j r - η j r) + ∑ i, ∑ r, η i r * (1 - δ i r)
    (∀ M ξ, L M ξ = Q + β / 2 * ∑ r, ∑ a, (M r a - Mη r a) ^ 2) ∧
    (∀ ξ, L Mη ξ = Q) ∧
    (∀ M ξ, Q ≤ L M ξ) ∧
    (Q = (-(1 / (2 * β)) * ∑ i, ∑ j, (∑ a, x i a * x j a) *
        ∑ r, (δ i r - η i r) * (δ j r - η j r) - ∑ i, ∑ r, η i r * δ i r) + m) ∧
    ((∀ i r, 0 ≤ η i r) → ∀ (M : Fin k → Fin n → ℝ) (ξ : Fin m → ℝ),
      (∀ i r, 1 - ξ i ≤ ∑ a, M (y i) a * x i a + δ i r - ∑ a, M r a * x i a) →
      Q ≤ β / 2 * ∑ r, ∑ a, M r a ^ 2 + ∑ i, ξ i) := by
  intro δ L Mη Q
  set c : Fin m → Fin k → ℝ := fun i r => δ i r - η i r with hc
  have hδsum : ∀ i (f : Fin k → ℝ), ∑ r, δ i r * f r = f (y i) := by
    intro i f; simp [δ]
  -- the cross term
  have key : ∀ M ξ, L M ξ = Q + β / 2 * ∑ r, ∑ a, (M r a - Mη r a) ^ 2 := by
    intro M ξ
    set T : ℝ := ∑ r, ∑ a, M r a * ∑ i, c i r * x i a with hT
    have hA : ∑ i, ξ i + ∑ i, ∑ r, η i r * (∑ a, M r a * x i a - ∑ a, M (y i) a * x i a -
        δ i r + 1 - ξ i) = -T + ∑ i, ∑ r, η i r * (1 - δ i r) := by
      have e1 : ∀ i, ∑ r, η i r * (∑ a, M r a * x i a - ∑ a, M (y i) a * x i a - δ i r + 1 - ξ i)
          = -∑ r, c i r * ∑ a, M r a * x i a + ∑ r, η i r * (1 - δ i r) - ξ i := by
        intro i
        have h1 : ∑ r, η i r * ∑ a, M (y i) a * x i a = ∑ r, δ i r * ∑ a, M r a * x i a := by
          rw [← sum_mul, hη1 i, one_mul, hδsum i (fun r => ∑ a, M r a * x i a)]
        have h2 : ∑ r, η i r * ξ i = ξ i := by rw [← sum_mul, hη1 i, one_mul]
        have : ∑ r, η i r * (∑ a, M r a * x i a - ∑ a, M (y i) a * x i a - δ i r + 1 - ξ i) =
            ∑ r, η i r * ∑ a, M r a * x i a - ∑ r, η i r * ∑ a, M (y i) a * x i a +
              ∑ r, η i r * (1 - δ i r) - ∑ r, η i r * ξ i := by
          rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun r _ => by ring
        rw [this, h1, h2]
        have : ∑ r, c i r * ∑ a, M r a * x i a =
            ∑ r, δ i r * ∑ a, M r a * x i a - ∑ r, η i r * ∑ a, M r a * x i a := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun r _ => by rw [hc]; ring
        rw [this]; ring
      rw [sum_congr rfl fun i _ => e1 i, sum_sub_distrib, sum_add_distrib, sum_neg_distrib]
      have hTe : ∑ i, ∑ r, c i r * ∑ a, M r a * x i a = T := by
        rw [hT, sum_comm]
        refine sum_congr rfl fun r _ => ?_
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
      rw [hTe]; ring
    have hB : β / 2 * ∑ r, ∑ a, (M r a - Mη r a) ^ 2 = β / 2 * ∑ r, ∑ a, M r a ^ 2 - T +
        1 / (2 * β) * ∑ r, ∑ a, (∑ i, c i r * x i a) ^ 2 := by
      have : ∀ r a, β / 2 * (M r a - Mη r a) ^ 2 = β / 2 * M r a ^ 2 -
          M r a * ∑ i, c i r * x i a + 1 / (2 * β) * (∑ i, c i r * x i a) ^ 2 := by
        intro r a; simp only [Mη, hc]; field_simp; ring
      simp_rw [mul_sum, sum_congr rfl fun r _ => sum_congr rfl fun a _ => this r a, sum_add_distrib,
        sum_sub_distrib, hT]
    have hC : ∑ r, ∑ a, (∑ i, c i r * x i a) ^ 2 =
        ∑ i, ∑ j, (∑ a, x i a * x j a) * ∑ r, c i r * c j r := by
      have e1 : ∀ r a, (∑ i, c i r * x i a) ^ 2 = ∑ i, ∑ j, c i r * x i a * (c j r * x j a) := by
        intro r a; rw [sq, sum_mul_sum]
      have e2 : ∀ i j, (∑ a, x i a * x j a) * ∑ r, c i r * c j r =
          ∑ a, ∑ r, x i a * x j a * (c i r * c j r) := by
        intro i j; rw [sum_mul_sum]
      simp_rw [e1, e2]
      calc ∑ r, ∑ a, ∑ i, ∑ j, c i r * x i a * (c j r * x j a)
          = ∑ r, ∑ i, ∑ j, ∑ a, c i r * x i a * (c j r * x j a) := by
            refine sum_congr rfl fun r _ => ?_
            rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
        _ = ∑ i, ∑ j, ∑ r, ∑ a, c i r * x i a * (c j r * x j a) := by
            rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
        _ = ∑ i, ∑ j, ∑ a, ∑ r, x i a * x j a * (c i r * c j r) := by
            refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun a _ => sum_congr rfl fun r _ => by ring
    have hL : L M ξ = β / 2 * ∑ r, ∑ a, M r a ^ 2 + (∑ i, ξ i + ∑ i, ∑ r, η i r *
        (∑ a, M r a * x i a - ∑ a, M (y i) a * x i a - δ i r + 1 - ξ i)) := by
      simp only [L]; ring
    rw [hL, hA, hB, hC]
    simp only [Q, hc]
    ring
  refine ⟨key, fun ξ => ?_, fun M ξ => ?_, ?_, ?_⟩
  · rw [key]; simp
  · rw [key]
    have : 0 ≤ ∑ r, ∑ a, (M r a - Mη r a) ^ 2 := sum_nonneg fun r _ => sum_nonneg fun a _ => sq_nonneg _
    nlinarith
  · simp only [Q]
    have : ∑ i, ∑ r, η i r * (1 - δ i r) = m - ∑ i, ∑ r, η i r * δ i r := by
      have : ∀ i, ∑ r, η i r * (1 - δ i r) = 1 - ∑ r, η i r * δ i r := by
        intro i; simp_rw [mul_sub, mul_one]; rw [sum_sub_distrib, hη1 i]
      rw [sum_congr rfl fun i _ => this i, sum_sub_distrib]; simp
    rw [this]; ring
  · intro hη0 M ξ hfeas
    have h1 : Q ≤ L M ξ := by
      rw [key]
      have : 0 ≤ ∑ r, ∑ a, (M r a - Mη r a) ^ 2 :=
        sum_nonneg fun r _ => sum_nonneg fun a _ => sq_nonneg _
      nlinarith
    have h2 : ∑ i, ∑ r, η i r * (∑ a, M r a * x i a - ∑ a, M (y i) a * x i a - δ i r + 1 - ξ i) ≤ 0 :=
      sum_nonpos fun i _ => sum_nonpos fun r _ =>
        mul_nonpos_of_nonneg_of_nonpos (hη0 i r) (by linarith [hfeas i r])
    have : L M ξ ≤ β / 2 * ∑ r, ∑ a, M r a ^ 2 + ∑ i, ξ i := by simp only [L]; linarith
    linarith

-- Prove2me | solution 1 for MaynardQuadratic.uniform_relative_error
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T14:19:18.748586+00:00
-- url     : https://prove2.me/submissions/7496a540-f676-4ad8-a607-e3ac94904eb4

import Mathlib
import Definitions.hex_76.hex_f5.Def_MaynardQuadraticCore

set_option autoImplicit false

open scoped BigOperators

noncomputable section

namespace MaynardQuadratic

lemma pairLinear_eq_one_add_deviation (A B C : ℂ) :
    pairLinear A B C = 1 + deviation A B C := by
  unfold pairLinear deviation
  ring

lemma one_sub_norm_lower {z : ℂ} {q : ℝ} (hq : q ≤ 1 / 2) (hz : ‖z‖ ≤ q) :
    1 / 2 ≤ ‖1 - z‖ := by
  have ht := norm_add_le (1 - z) z
  simp only [sub_add_cancel, norm_one] at ht
  linarith

lemma one_sub_norm_upper {z : ℂ} {q : ℝ} (hq : q ≤ 1 / 2) (hz : ‖z‖ ≤ q) :
    ‖1 - z‖ ≤ 3 / 2 := by
  calc
    ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
    _ ≤ 3 / 2 := by simp only [norm_one]; linarith

lemma one_sub_ne_zero {z : ℂ} {q : ℝ} (hq : q ≤ 1 / 2) (hz : ‖z‖ ≤ q) :
    1 - z ≠ 0 := by
  intro h
  have hl := one_sub_norm_lower hq hz
  rw [h, norm_zero] at hl
  norm_num at hl

lemma pairFactor_sub_pairLinear (A B C : ℂ) (hC : 1 - C ≠ 0) :
    pairFactor A B C - pairLinear A B C =
      (A - C) * (B - C) / (1 - C) := by
  unfold pairFactor pairLinear
  field_simp
  ring

lemma deviation_norm_le {A B C : ℂ} {q : ℝ}
    (hA : ‖A‖ ≤ q) (hB : ‖B‖ ≤ q) (hC : ‖C‖ ≤ q) :
    ‖deviation A B C‖ ≤ 3 * q := by
  unfold deviation
  calc
    ‖-A - B + C‖ ≤ ‖-A - B‖ + ‖C‖ := norm_add_le _ _
    _ ≤ (‖A‖ + ‖B‖) + ‖C‖ := by
      gcongr
      simpa only [norm_neg] using norm_sub_le (-A) B
    _ ≤ 3 * q := by linarith

lemma pairLinear_norm_le {A B C : ℂ} {q : ℝ} (hq : q ≤ 1 / 2)
    (hA : ‖A‖ ≤ q) (hB : ‖B‖ ≤ q) (hC : ‖C‖ ≤ q) :
    ‖pairLinear A B C‖ ≤ 5 / 2 := by
  rw [pairLinear_eq_one_add_deviation]
  calc
    ‖1 + deviation A B C‖ ≤ ‖(1 : ℂ)‖ + ‖deviation A B C‖ := norm_add_le _ _
    _ ≤ 5 / 2 := by
      have hd := deviation_norm_le hA hB hC
      simp only [norm_one]
      linarith

lemma pairFactor_norm_le {A B C : ℂ} {q : ℝ} (hq : q ≤ 1 / 2)
    (hA : ‖A‖ ≤ q) (hB : ‖B‖ ≤ q) (hC : ‖C‖ ≤ q) :
    ‖pairFactor A B C‖ ≤ 9 / 2 := by
  have hAu := one_sub_norm_upper hq hA
  have hBu := one_sub_norm_upper hq hB
  have hCl := one_sub_norm_lower hq hC
  have hprod : ‖1 - A‖ * ‖1 - B‖ ≤ (3 / 2 : ℝ) * (3 / 2) := by
    exact mul_le_mul hAu hBu (norm_nonneg _) (by norm_num)
  have hdiv := div_le_div₀ (by positivity : (0 : ℝ) ≤ (3 / 2) * (3 / 2))
    hprod (by norm_num : (0 : ℝ) < 1 / 2) hCl
  unfold pairFactor
  rw [norm_div, norm_mul]
  exact hdiv.trans_eq (by norm_num)

lemma pairFactor_norm_lower {A B C : ℂ} {q : ℝ} (hq : q ≤ 1 / 2)
    (hA : ‖A‖ ≤ q) (hB : ‖B‖ ≤ q) (hC : ‖C‖ ≤ q) :
    1 / 6 ≤ ‖pairFactor A B C‖ := by
  have hAl := one_sub_norm_lower hq hA
  have hBl := one_sub_norm_lower hq hB
  have hCu := one_sub_norm_upper hq hC
  have hprod : (1 / 2 : ℝ) * (1 / 2) ≤ ‖1 - A‖ * ‖1 - B‖ := by
    exact mul_le_mul hAl hBl (by norm_num) (norm_nonneg _)
  have hpos : 0 < ‖1 - C‖ := lt_of_lt_of_le (by norm_num) (one_sub_norm_lower hq hC)
  unfold pairFactor
  rw [norm_div, norm_mul]
  apply (le_div_iff₀ hpos).2
  nlinarith

lemma pairFactor_sub_pairLinear_norm_le {A B C : ℂ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (hA : ‖A‖ ≤ q) (hB : ‖B‖ ≤ q) (hC : ‖C‖ ≤ q) :
    ‖pairFactor A B C - pairLinear A B C‖ ≤ 8 * q ^ 2 := by
  have hAC : ‖A - C‖ ≤ 2 * q := by
    calc
      ‖A - C‖ ≤ ‖A‖ + ‖C‖ := norm_sub_le _ _
      _ ≤ 2 * q := by linarith
  have hBC : ‖B - C‖ ≤ 2 * q := by
    calc
      ‖B - C‖ ≤ ‖B‖ + ‖C‖ := norm_sub_le _ _
      _ ≤ 2 * q := by linarith
  have hprod : ‖A - C‖ * ‖B - C‖ ≤ (2 * q) * (2 * q) := by
    exact mul_le_mul hAC hBC (norm_nonneg _) (by positivity)
  have hCl := one_sub_norm_lower hq hC
  have hdiv := div_le_div₀ (by positivity : (0 : ℝ) ≤ (2 * q) * (2 * q))
    hprod (by norm_num : (0 : ℝ) < 1 / 2) hCl
  rw [pairFactor_sub_pairLinear A B C (one_sub_ne_zero hq hC), norm_div, norm_mul]
  exact hdiv.trans_eq (by ring)

lemma prod_norm_le_pow : ∀ (k : ℕ) (x : Fin k → ℂ) (M : ℝ),
    0 ≤ M → (∀ i, ‖x i‖ ≤ M) → ‖∏ i, x i‖ ≤ M ^ k := by
  intro k
  induction k with
  | zero => intros; simp
  | succ n ih =>
      intro x M hM hx
      rw [Fin.prod_univ_succ, norm_mul]
      have htail : ‖∏ i : Fin n, x i.succ‖ ≤ M ^ n :=
        ih (fun i => x i.succ) M hM (fun i => hx i.succ)
      calc
        ‖x 0‖ * ‖∏ i : Fin n, x i.succ‖ ≤ M * M ^ n :=
          mul_le_mul (hx 0) htail (norm_nonneg _) hM
        _ = M ^ (n + 1) := by ring

lemma prod_sub_prod_norm_le : ∀ (k : ℕ) (x y : Fin k → ℂ) (M δ : ℝ),
    1 ≤ M → 0 ≤ δ → (∀ i, ‖x i‖ ≤ M) → (∀ i, ‖y i‖ ≤ M) →
    (∀ i, ‖x i - y i‖ ≤ δ) →
    ‖(∏ i, x i) - (∏ i, y i)‖ ≤ (k : ℝ) * M ^ k * δ := by
  intro k
  induction k with
  | zero => intros; simp
  | succ n ih =>
      intro x y M δ hM hδ hx hy hxy
      have hM0 : 0 ≤ M := zero_le_one.trans hM
      have htail := ih (fun i => x i.succ) (fun i => y i.succ) M δ hM hδ
        (fun i => hx i.succ) (fun i => hy i.succ) (fun i => hxy i.succ)
      have hyprod : ‖∏ i : Fin n, y i.succ‖ ≤ M ^ n :=
        prod_norm_le_pow n (fun i => y i.succ) M hM0 (fun i => hy i.succ)
      have hpow : M ^ n ≤ M ^ (n + 1) := by
        exact pow_le_pow_right₀ hM (Nat.le_succ n)
      rw [Fin.prod_univ_succ x, Fin.prod_univ_succ y]
      calc
        ‖x 0 * (∏ i : Fin n, x i.succ) - y 0 * (∏ i : Fin n, y i.succ)‖ =
            ‖x 0 * ((∏ i : Fin n, x i.succ) - (∏ i : Fin n, y i.succ)) +
              (x 0 - y 0) * (∏ i : Fin n, y i.succ)‖ := by congr 1; ring
        _ ≤ ‖x 0‖ * ‖(∏ i : Fin n, x i.succ) - (∏ i : Fin n, y i.succ)‖ +
              ‖x 0 - y 0‖ * ‖∏ i : Fin n, y i.succ‖ := by
          exact (norm_add_le _ _).trans (add_le_add
            (le_of_eq (norm_mul _ _)) (le_of_eq (norm_mul _ _)))
        _ ≤ M * ((n : ℝ) * M ^ n * δ) + δ * M ^ n := by
          exact add_le_add
            (mul_le_mul (hx 0) htail (norm_nonneg _) hM0)
            (mul_le_mul (hxy 0) hyprod (norm_nonneg _) hδ)
        _ = ((n : ℝ) * M ^ (n + 1) + M ^ n) * δ := by rw [pow_succ]; ring
        _ ≤ ((n : ℝ) * M ^ (n + 1) + M ^ (n + 1)) * δ := by gcongr
        _ = ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) * δ := by push_cast; ring

lemma sum_norm_le (k : ℕ) (z : Fin k → ℂ) (δ : ℝ)
    (hz : ∀ i, ‖z i‖ ≤ δ) : ‖∑ i, z i‖ ≤ (k : ℝ) * δ := by
  calc
    ‖∑ i, z i‖ ≤ ∑ i, ‖z i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin k, δ := Finset.sum_le_sum (fun i _ => hz i)
    _ = (k : ℝ) * δ := by simp

lemma prod_one_add_sub_linear_norm_le : ∀ (k : ℕ) (z : Fin k → ℂ) (M δ : ℝ),
    1 ≤ M → 0 ≤ δ → (∀ i, ‖z i‖ ≤ δ) → (∀ i, ‖1 + z i‖ ≤ M) →
    ‖(∏ i, (1 + z i)) - (1 + ∑ i, z i)‖ ≤ (k : ℝ) ^ 2 * M ^ k * δ ^ 2 := by
  intro k
  induction k with
  | zero => intros; simp
  | succ n ih =>
      intro z M δ hM hδ hz h1z
      have hM0 : 0 ≤ M := zero_le_one.trans hM
      have htail := ih (fun i => z i.succ) M δ hM hδ
        (fun i => hz i.succ) (fun i => h1z i.succ)
      have hsum : ‖∑ i : Fin n, z i.succ‖ ≤ (n : ℝ) * δ :=
        sum_norm_le n (fun i => z i.succ) δ (fun i => hz i.succ)
      have hpow : 1 ≤ M ^ (n + 1) := one_le_pow₀ hM
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      calc
        ‖(1 + z 0) * (∏ i : Fin n, (1 + z i.succ)) -
            (1 + (z 0 + ∑ i : Fin n, z i.succ))‖ =
            ‖(1 + z 0) * ((∏ i : Fin n, (1 + z i.succ)) -
              (1 + ∑ i : Fin n, z i.succ)) +
              (∑ i : Fin n, z i.succ) * z 0‖ := by congr 1; ring
        _ ≤ ‖1 + z 0‖ * ‖(∏ i : Fin n, (1 + z i.succ)) -
              (1 + ∑ i : Fin n, z i.succ)‖ +
              ‖∑ i : Fin n, z i.succ‖ * ‖z 0‖ := by
          exact (norm_add_le _ _).trans (add_le_add
            (le_of_eq (norm_mul _ _)) (le_of_eq (norm_mul _ _)))
        _ ≤ M * ((n : ℝ) ^ 2 * M ^ n * δ ^ 2) + ((n : ℝ) * δ) * δ := by
          exact add_le_add
            (mul_le_mul (h1z 0) htail (norm_nonneg _) hM0)
            (mul_le_mul hsum (hz 0) (norm_nonneg _) (by positivity))
        _ = ((n : ℝ) ^ 2 * M ^ (n + 1) + (n : ℝ)) * δ ^ 2 := by
          rw [pow_succ]
          ring
        _ ≤ (((n + 1 : ℕ) : ℝ) ^ 2 * M ^ (n + 1)) * δ ^ 2 := by
          have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          have hT : 0 ≤ M ^ (n + 1) := pow_nonneg hM0 _
          have hnT : (n : ℝ) ≤ (2 * (n : ℝ) + 1) * M ^ (n + 1) := by
            calc
              (n : ℝ) = (n : ℝ) * 1 := by ring
              _ ≤ (n : ℝ) * M ^ (n + 1) := mul_le_mul_of_nonneg_left hpow hn
              _ ≤ (2 * (n : ℝ) + 1) * M ^ (n + 1) := by nlinarith
          have hcoef : (n : ℝ) ^ 2 * M ^ (n + 1) + (n : ℝ) ≤
              ((n + 1 : ℕ) : ℝ) ^ 2 * M ^ (n + 1) := by
            push_cast
            nlinarith
          exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg δ)

lemma pow_le_prod_norm : ∀ (k : ℕ) (x : Fin k → ℂ) (c : ℝ),
    0 ≤ c → (∀ i, c ≤ ‖x i‖) → c ^ k ≤ ‖∏ i, x i‖ := by
  intro k
  induction k with
  | zero => intros; simp
  | succ n ih =>
      intro x c hc hx
      rw [Fin.prod_univ_succ, norm_mul]
      have htail := ih (fun i => x i.succ) c hc (fun i => hx i.succ)
      calc
        c ^ (n + 1) = c * c ^ n := by ring
        _ ≤ ‖x 0‖ * ‖∏ i : Fin n, x i.succ‖ :=
          mul_le_mul (hx 0) htail (pow_nonneg hc _) (norm_nonneg _)

end MaynardQuadratic


namespace MaynardQuadratic

lemma quadraticCoefficient_nonneg (k : ℕ) : 0 ≤ quadraticCoefficient k := by
  unfold quadraticCoefficient
  positivity

theorem abstract_relative_error (k : ℕ) (A B C D E F : Fin k → ℂ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (hA : ∀ i, ‖A i‖ ≤ q) (hB : ∀ i, ‖B i‖ ≤ q) (hC : ∀ i, ‖C i‖ ≤ q)
    (hD : ∀ i, ‖D i‖ ≤ q) (hE : ∀ i, ‖E i‖ ≤ q) (hF : ∀ i, ‖F i‖ ≤ q) :
    eulerLocalProduct A B C D E F ≠ 0 ∧
      ‖linearLocalSum A B C D E F / eulerLocalProduct A B C D E F - 1‖ ≤
        comparisonConstant k * q ^ 2 := by
  let x : Fin k → ℂ := fun i =>
    pairFactor (A i) (B i) (C i) * pairFactor (D i) (E i) (F i)
  let y : Fin k → ℂ := fun i =>
    pairLinear (A i) (B i) (C i) * pairLinear (D i) (E i) (F i)
  let z : Fin k → ℂ := fun i =>
    1 + (deviation (A i) (B i) (C i) + deviation (D i) (E i) (F i))
  have hx : ∀ i, ‖x i‖ ≤ 21 := by
    intro i
    have hu := pairFactor_norm_le hq (hA i) (hB i) (hC i)
    have hv := pairFactor_norm_le hq (hD i) (hE i) (hF i)
    dsimp only [x]
    rw [norm_mul]
    calc
      ‖pairFactor (A i) (B i) (C i)‖ * ‖pairFactor (D i) (E i) (F i)‖ ≤
          (9 / 2 : ℝ) * (9 / 2) :=
        mul_le_mul hu hv (norm_nonneg _) (by norm_num)
      _ ≤ 21 := by norm_num
  have hy7 : ∀ i, ‖y i‖ ≤ 7 := by
    intro i
    have hu := pairLinear_norm_le hq (hA i) (hB i) (hC i)
    have hv := pairLinear_norm_le hq (hD i) (hE i) (hF i)
    dsimp only [y]
    rw [norm_mul]
    calc
      ‖pairLinear (A i) (B i) (C i)‖ * ‖pairLinear (D i) (E i) (F i)‖ ≤
          (5 / 2 : ℝ) * (5 / 2) :=
        mul_le_mul hu hv (norm_nonneg _) (by norm_num)
      _ ≤ 7 := by norm_num
  have hy21 : ∀ i, ‖y i‖ ≤ 21 := fun i => (hy7 i).trans (by norm_num)
  have hz4 : ∀ i, ‖z i‖ ≤ 4 := by
    intro i
    have ha := deviation_norm_le (hA i) (hB i) (hC i)
    have hb := deviation_norm_le (hD i) (hE i) (hF i)
    dsimp only [z]
    calc
      ‖1 + (deviation (A i) (B i) (C i) + deviation (D i) (E i) (F i))‖ ≤
          ‖(1 : ℂ)‖ + ‖deviation (A i) (B i) (C i) + deviation (D i) (E i) (F i)‖ :=
        norm_add_le _ _
      _ ≤ 1 + (‖deviation (A i) (B i) (C i)‖ + ‖deviation (D i) (E i) (F i)‖) := by
        rw [norm_one]
        gcongr
        exact norm_add_le _ _
      _ ≤ 4 := by linarith
  have hxy : ∀ i, ‖x i - y i‖ ≤ 56 * q ^ 2 := by
    intro i
    have hu := pairFactor_norm_le hq (hD i) (hE i) (hF i)
    have hl := pairLinear_norm_le hq (hA i) (hB i) (hC i)
    have hru := pairFactor_sub_pairLinear_norm_le hq0 hq (hA i) (hB i) (hC i)
    have hrv := pairFactor_sub_pairLinear_norm_le hq0 hq (hD i) (hE i) (hF i)
    dsimp only [x, y]
    calc
      ‖pairFactor (A i) (B i) (C i) * pairFactor (D i) (E i) (F i) -
          pairLinear (A i) (B i) (C i) * pairLinear (D i) (E i) (F i)‖ =
          ‖(pairFactor (A i) (B i) (C i) - pairLinear (A i) (B i) (C i)) *
              pairFactor (D i) (E i) (F i) +
            pairLinear (A i) (B i) (C i) *
              (pairFactor (D i) (E i) (F i) - pairLinear (D i) (E i) (F i))‖ := by
        congr 1
        ring
      _ ≤ ‖pairFactor (A i) (B i) (C i) - pairLinear (A i) (B i) (C i)‖ *
              ‖pairFactor (D i) (E i) (F i)‖ +
            ‖pairLinear (A i) (B i) (C i)‖ *
              ‖pairFactor (D i) (E i) (F i) - pairLinear (D i) (E i) (F i)‖ := by
        exact (norm_add_le _ _).trans (add_le_add
          (le_of_eq (norm_mul _ _)) (le_of_eq (norm_mul _ _)))
      _ ≤ (8 * q ^ 2) * (9 / 2) + (5 / 2) * (8 * q ^ 2) := by
        exact add_le_add
          (mul_le_mul hru hu (norm_nonneg _) (by positivity))
          (mul_le_mul hl hrv (norm_nonneg _) (by norm_num))
      _ = 56 * q ^ 2 := by ring
  have hyz : ∀ i, ‖y i - z i‖ ≤ 9 * q ^ 2 := by
    intro i
    have ha := deviation_norm_le (hA i) (hB i) (hC i)
    have hb := deviation_norm_le (hD i) (hE i) (hF i)
    dsimp only [y, z]
    rw [pairLinear_eq_one_add_deviation, pairLinear_eq_one_add_deviation]
    calc
      ‖(1 + deviation (A i) (B i) (C i)) * (1 + deviation (D i) (E i) (F i)) -
          (1 + (deviation (A i) (B i) (C i) + deviation (D i) (E i) (F i)))‖ =
          ‖deviation (A i) (B i) (C i) * deviation (D i) (E i) (F i)‖ := by
        congr 1
        ring
      _ = ‖deviation (A i) (B i) (C i)‖ * ‖deviation (D i) (E i) (F i)‖ := norm_mul _ _
      _ ≤ (3 * q) * (3 * q) :=
        mul_le_mul ha hb (norm_nonneg _) (by positivity)
      _ = 9 * q ^ 2 := by ring
  have hRT : ‖(∏ i, x i) - (∏ i, y i)‖ ≤
      (k : ℝ) * 21 ^ k * (56 * q ^ 2) :=
    prod_sub_prod_norm_le k x y 21 (56 * q ^ 2) (by norm_num) (by positivity)
      hx hy21 hxy
  have hTU : ‖(∏ i, y i) - (∏ i, z i)‖ ≤
      (k : ℝ) * 7 ^ k * (9 * q ^ 2) := by
    apply prod_sub_prod_norm_le k y z 7 (9 * q ^ 2) (by norm_num) (by positivity)
      hy7
    · intro i
      exact (hz4 i).trans (by norm_num)
    · exact hyz
  have hUK : ‖(∏ i, z i) - linearLocalSum A B C D E F‖ ≤
      (k : ℝ) ^ 2 * 4 ^ k * (36 * q ^ 2) := by
    have h := prod_one_add_sub_linear_norm_le k
      (fun i => deviation (A i) (B i) (C i) + deviation (D i) (E i) (F i))
      4 (6 * q) (by norm_num) (by positivity)
    have hz : ∀ i, ‖deviation (A i) (B i) (C i) + deviation (D i) (E i) (F i)‖ ≤
        6 * q := by
      intro i
      have ha := deviation_norm_le (hA i) (hB i) (hC i)
      have hb := deviation_norm_le (hD i) (hE i) (hF i)
      exact (norm_add_le _ _).trans (by linarith)
    specialize h hz (fun i => hz4 i)
    have heq : (fun i => 1 + (deviation (A i) (B i) (C i) +
        deviation (D i) (E i) (F i))) = z := rfl
    change ‖(∏ i, z i) - (1 + ∑ i, (deviation (A i) (B i) (C i) +
      deviation (D i) (E i) (F i)))‖ ≤ (k : ℝ) ^ 2 * 4 ^ k * (6 * q) ^ 2 at h
    change ‖(∏ i, z i) - (1 + ∑ i, (deviation (A i) (B i) (C i) +
      deviation (D i) (E i) (F i)))‖ ≤ (k : ℝ) ^ 2 * 4 ^ k * (36 * q ^ 2)
    exact h.trans_eq (by ring)
  have hRK : ‖(∏ i, x i) - linearLocalSum A B C D E F‖ ≤
      quadraticCoefficient k * q ^ 2 := by
    calc
      ‖(∏ i, x i) - linearLocalSum A B C D E F‖ =
          ‖((∏ i, x i) - (∏ i, y i)) + ((∏ i, y i) - (∏ i, z i)) +
            ((∏ i, z i) - linearLocalSum A B C D E F)‖ := by congr 1; ring
      _ ≤ ‖(∏ i, x i) - (∏ i, y i)‖ + ‖(∏ i, y i) - (∏ i, z i)‖ +
            ‖(∏ i, z i) - linearLocalSum A B C D E F‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (k : ℝ) * 21 ^ k * (56 * q ^ 2) + (k : ℝ) * 7 ^ k * (9 * q ^ 2) +
            (k : ℝ) ^ 2 * 4 ^ k * (36 * q ^ 2) := add_le_add (add_le_add hRT hTU) hUK
      _ = quadraticCoefficient k * q ^ 2 := by unfold quadraticCoefficient; ring
  have hxlower : ∀ i, (1 / 36 : ℝ) ≤ ‖x i‖ := by
    intro i
    have hu := pairFactor_norm_lower hq (hA i) (hB i) (hC i)
    have hv := pairFactor_norm_lower hq (hD i) (hE i) (hF i)
    dsimp only [x]
    rw [norm_mul]
    calc
      (1 / 36 : ℝ) = (1 / 6 : ℝ) * (1 / 6) := by norm_num
      _ ≤ ‖pairFactor (A i) (B i) (C i)‖ * ‖pairFactor (D i) (E i) (F i)‖ :=
        mul_le_mul hu hv (by norm_num) (norm_nonneg _)
  have hRlower : (1 / 36 : ℝ) ^ k ≤ ‖∏ i, x i‖ :=
    pow_le_prod_norm k x (1 / 36) (by norm_num) hxlower
  have hRpos : 0 < ‖∏ i, x i‖ :=
    lt_of_lt_of_le (pow_pos (by norm_num) k) hRlower
  have hR0 : (∏ i, x i) ≠ 0 := norm_pos_iff.mp hRpos
  have hscale : 1 ≤ 36 ^ k * ‖∏ i, x i‖ := by
    calc
      (1 : ℝ) = 36 ^ k * (1 / 36 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ 36 ^ k * ‖∏ i, x i‖ := mul_le_mul_of_nonneg_left hRlower (by positivity)
  change (∏ i, x i) ≠ 0 ∧
    ‖linearLocalSum A B C D E F / (∏ i, x i) - 1‖ ≤ comparisonConstant k * q ^ 2
  refine ⟨hR0, ?_⟩
  rw [show linearLocalSum A B C D E F / (∏ i, x i) - 1 =
    (linearLocalSum A B C D E F - (∏ i, x i)) / (∏ i, x i) by field_simp]
  rw [norm_div, norm_sub_rev]
  apply (div_le_iff₀ hRpos).2
  calc
    ‖(∏ i, x i) - linearLocalSum A B C D E F‖ ≤ quadraticCoefficient k * q ^ 2 := hRK
    _ = quadraticCoefficient k * q ^ 2 * 1 := by ring
    _ ≤ quadraticCoefficient k * q ^ 2 * (36 ^ k * ‖∏ i, x i‖) :=
      mul_le_mul_of_nonneg_left hscale
        (mul_nonneg (quadraticCoefficient_nonneg k) (sq_nonneg q))
    _ = comparisonConstant k * q ^ 2 * ‖∏ i, x i‖ := by
      unfold comparisonConstant
      ring

end MaynardQuadratic


namespace MaynardQuadratic

lemma norm_localPower_le (p : ℕ) (hp : 2 ≤ p) (z : ℂ) (hz : 0 < z.re) :
    ‖localPower p z‖ ≤ (p : ℝ)⁻¹ := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_trans (by norm_num) hp)
  have hpR0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans_le hpR
  unfold localPower
  rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < p)]
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re]
  calc
    (p : ℝ) ^ (-1 - z.re) ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hpR (by linarith)
    _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _


end MaynardQuadratic

open MaynardQuadratic

theorem solution (k p : ℕ) (hp : p.Prime) (s s' r r' : Fin k → ℂ)
    (hs : ∀ i, 0 < (s i).re) (hs' : ∀ i, 0 < (s' i).re)
    (hr : ∀ i, 0 < (r i).re) (hr' : ∀ i, 0 < (r' i).re) :
    maynardEulerLocalProduct k p s s' r r' ≠ 0 ∧
      ‖maynardLinearLocalSum k p s s' r r' /
          maynardEulerLocalProduct k p s s' r r' - 1‖ ≤
        comparisonConstant k * (p : ℝ) ^ (-2 : ℤ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpR0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpR2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  let q : ℝ := (p : ℝ)⁻¹
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hq : q ≤ 1 / 2 := by
    dsimp only [q]
    simpa only [one_div] using
      (one_div_le_one_div hpR0 (by norm_num : (0 : ℝ) < 2)).2 hpR2
  have hnorm : ∀ z : ℂ, 0 < z.re → ‖localPower p z‖ ≤ q := by
    intro z hz
    exact norm_localPower_le p hp2 z hz
  have hS : ∀ i, 0 < (s i + s' i).re := by
    intro i
    simp only [Complex.add_re]
    exact add_pos (hs i) (hs' i)
  have hR : ∀ i, 0 < (r i + r' i).re := by
    intro i
    simp only [Complex.add_re]
    exact add_pos (hr i) (hr' i)
  have hqpow : q ^ 2 = (p : ℝ) ^ (-2 : ℤ) := by
    dsimp only [q]
    simp [zpow_neg, inv_pow]
  unfold maynardLinearLocalSum maynardEulerLocalProduct
  rw [← hqpow]
  exact abstract_relative_error k
    (fun i => localPower p (s i)) (fun i => localPower p (s' i))
    (fun i => localPower p (s i + s' i))
    (fun i => localPower p (r i)) (fun i => localPower p (r' i))
    (fun i => localPower p (r i + r' i)) q hq0 hq
    (fun i => hnorm (s i) (hs i)) (fun i => hnorm (s' i) (hs' i))
    (fun i => hnorm (s i + s' i) (hS i))
    (fun i => hnorm (r i) (hr i)) (fun i => hnorm (r' i) (hr' i))
    (fun i => hnorm (r i + r' i) (hR i))


namespace MaynardQuadratic

lemma maynardLinearLocalSum_eq (k p : ℕ) (s s' r r' : Fin k → ℂ) :
    maynardLinearLocalSum k p s s' r r' =
      1 + ∑ i, (-localPower p (s i) - localPower p (s' i) +
        localPower p (s i + s' i) - localPower p (r i) - localPower p (r' i) +
        localPower p (r i + r' i)) := by
  unfold maynardLinearLocalSum linearLocalSum
  refine congrArg (fun t : ℂ => 1 + t) (Finset.sum_congr rfl ?_)
  intro i _hi
  unfold deviation
  ring

lemma pairFactor_mul_pairFactor (A B C D E F : ℂ)
    (hC : 1 - C ≠ 0) (hF : 1 - F ≠ 0) :
    pairFactor A B C * pairFactor D E F =
      (1 - A) * (1 - B) * (1 - D) * (1 - E) / ((1 - C) * (1 - F)) := by
  unfold pairFactor
  field_simp

end MaynardQuadratic

#print axioms solution

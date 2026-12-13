-- Prove2me | solution 1 for QNonlinSingle.lemma_S21
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T21:20:18.050918+00:00
-- url     : https://prove2.me/submissions/fa00a9c1-baf9-4ecb-b8e3-9decf05309d3

import Mathlib
import Definitions.hex_d0.hex_ea.Def_QNonlinSingle_LowerBound
noncomputable section
open QNonlinSingle

namespace S21Proof

private def root (t : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / t)

private def phase (t b : ℕ) : ℂ :=
  Complex.exp (b * (Real.pi : ℂ) * Complex.I / t)

private def node (t b j : ℕ) : ℂ := phase t b * root t ^ j

private lemma root_ne (t : ℕ) : root t ≠ 0 := Complex.exp_ne_zero _

private lemma node_eq (t b j : ℕ) :
    node t b j =
    Complex.exp (((((2 * (j : ℝ) + b) * Real.pi / t) : ℝ) : ℂ) * Complex.I) := by
  unfold node phase root
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma node_ne (t b j : ℕ) : node t b j ≠ 0 := by
  rw [node_eq]
  exact Complex.exp_ne_zero _

private lemma node_last {t : ℕ} (ht : t ≠ 0) (b j : ℕ) :
    node t b j ^ t = (-1 : ℂ) ^ b := by
  have hr : root t ^ t = 1 := (Complex.isPrimitiveRoot_exp t ht).pow_eq_one
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  unfold node phase
  rw [mul_pow, ← pow_mul, Nat.mul_comm j, pow_mul, hr, one_pow, mul_one,
      ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
  congr 1
  field_simp

private lemma template_node (t : ℕ) (b : Fin 2) (j : Fin t) :
    (template t b j : ℂ) =
      (node t b j + 1) ^ 2 / node t b j / (2 * (t : ℂ)) := by
  have hn := node_ne t b j
  unfold template
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_cos,
      Complex.cos, neg_mul, Complex.exp_neg, ← node_eq, Complex.ofReal_natCast]
  rw [div_mul_eq_div_div]
  congr 1
  field_simp
  ring

private def coeffSum (t b k m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range t, node t b j ^ m / node t b j ^ k

private lemma coeffSum_mid (t b k : ℕ) : coeffSum t b k k = t := by
  simp [coeffSum, div_self (pow_ne_zero _ (node_ne _ _ _))]

private lemma coeffSum_zero {t k m : ℕ} (b : ℕ) (ht : t ≠ 0) (hne : m ≠ k)
    (h₁ : m < k + t) (h₂ : k < m + t) : coeffSum t b k m = 0 := by
  have hprim : IsPrimitiveRoot (root t) t := Complex.isPrimitiveRoot_exp t ht
  have hgap (a c : ℕ) (hca : c < a) (hac : a - c < t) :
      root t ^ a ≠ root t ^ c := by
    intro h
    apply Nat.not_dvd_of_pos_of_lt (by omega : 0 < a - c) hac
    rw [← hprim.pow_eq_one_iff_dvd, pow_sub₀ _ (root_ne t) hca.le, h,
      mul_inv_cancel₀ (pow_ne_zero _ (root_ne t))]
  have hratio : root t ^ m / root t ^ k ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (pow_ne_zero _ (root_ne t))]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hgap k m hlt (by omega)).symm
    · exact hgap m k hgt (by omega)
  have hpow : (root t ^ m / root t ^ k) ^ t = 1 := by
    rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m t, Nat.mul_comm k t,
        pow_mul, pow_mul, hprim.pow_eq_one, one_pow, one_pow, div_one]
  calc
    coeffSum t b k m = (phase t b ^ m / phase t b ^ k) *
        ∑ j ∈ Finset.range t, (root t ^ m / root t ^ k) ^ j := by
      unfold coeffSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold node
      rw [mul_pow, mul_pow, div_pow, div_mul_div_comm,
          ← pow_mul, ← pow_mul, Nat.mul_comm j m, Nat.mul_comm j k, pow_mul, pow_mul]
    _ = 0 := by rw [geom_sum_eq hratio, hpow, sub_self, zero_div, mul_zero]

private lemma coeffSum_first {t : ℕ} (ht : t ≠ 0) (b : ℕ) :
    coeffSum t b t 0 = (t : ℂ) * (-1 : ℂ) ^ b := by
  simp [coeffSum, node_last ht, ← inv_pow]

private lemma coeffSum_last {t : ℕ} (ht : t ≠ 0) (b : ℕ) :
    coeffSum t b t (2 * t) = (t : ℂ) * (-1 : ℂ) ^ b := by
  simp [coeffSum, two_mul, pow_add, node_last ht]

private lemma moment_expansion (t : ℕ) (b : Fin 2) (k : ℕ) :
    (templateMoment t b k : ℂ) =
      (∑ m ∈ Finset.range (2 * k + 1), coeffSum t b k m * ((2 * k).choose m : ℂ)) /
      (2 * (t : ℂ)) ^ k := by
  unfold templateMoment
  rw [Complex.ofReal_sum, Finset.sum_div]
  simp only [coeffSum, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => ∑ m ∈ Finset.range (2 * k + 1),
      node t b j ^ m / node t b j ^ k * ((2 * k).choose m : ℂ) / (2 * (t : ℂ)) ^ k)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.ofReal_pow, template_node, div_pow, div_pow, ← pow_mul, add_pow,
    Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  rw [one_pow, mul_one, div_mul_eq_mul_div]

private lemma moment_value {t : ℕ} (ht : t ≠ 0) (b : Fin 2) (k : ℕ) (v : ℝ)
    (h : (∑ m ∈ Finset.range (2 * k + 1), coeffSum t b k m * ((2 * k).choose m : ℂ)) =
      (t : ℂ) * (v : ℂ)) :
    templateMoment t b k = (t : ℝ) ^ (1 - (k : ℤ)) * 2 ^ (-(k : ℤ)) * v := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  rw [zpow_sub₀ ht', zpow_one, zpow_natCast, zpow_neg, zpow_natCast]
  apply Complex.ofReal_inj.mp
  rw [moment_expansion, h, mul_pow]
  push_cast
  ring

private lemma moment_lt {t k : ℕ} (b : Fin 2) (hk : k < t) :
    templateMoment t b k =
      (t : ℝ) ^ (1 - (k : ℤ)) * 2 ^ (-(k : ℤ)) * ((2 * k).choose k : ℝ) := by
  apply moment_value (by omega)
  rw [Finset.sum_eq_single k]
  · rw [coeffSum_mid, Complex.ofReal_natCast]
  · intro m hm hne
    rw [Finset.mem_range] at hm
    rw [coeffSum_zero _ (by omega) hne (by omega) (by omega), zero_mul]
  · intro h
    rw [Finset.mem_range] at h
    omega

private lemma moment_eq {t : ℕ} (b : Fin 2) (ht : 2 ≤ t) :
    templateMoment t b t =
      (t : ℝ) ^ (1 - (t : ℤ)) * 2 ^ (-(t : ℤ)) *
      (((2 * t).choose t : ℝ) + 2 * (-1) ^ (b : ℕ)) := by
  have ht₀ : t ≠ 0 := by omega
  apply moment_value ht₀
  have hs : ({0, t, 2 * t} : Finset ℕ) ⊆ Finset.range (2 * t + 1) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hs]
  · have h₀ : 0 ∉ ({t, 2 * t} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have h₁ : t ∉ ({2 * t} : Finset ℕ) := by
      rw [Finset.mem_singleton]
      omega
    rw [Finset.sum_insert h₀, Finset.sum_insert h₁, Finset.sum_singleton, coeffSum_first ht₀,
        coeffSum_mid, coeffSum_last ht₀, Nat.choose_zero_right, Nat.choose_self]
    push_cast
    ring
  · intro m hm hne
    rw [Finset.mem_range] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hne
    rw [coeffSum_zero (t := t) (k := t) (m := m) _ ht₀ (by omega) (by omega) (by omega),
      zero_mul]

end S21Proof
open S21Proof

theorem solution (t : ℕ) (ht : 2 ≤ t) :
    (∀ b : Fin 2, (∀ j, 0 ≤ template t b j) ∧ ∑ j, template t b j = 1) ∧
    (∀ b : Fin 2, ∀ k : ℕ, 1 ≤ k → k < t →
      templateMoment t b k = (t : ℝ) ^ (1 - (k : ℤ)) * 2 ^ (-(k : ℤ)) * ((2 * k).choose k : ℝ)) ∧
    (∀ b : Fin 2, templateMoment t b t =
      (t : ℝ) ^ (1 - (t : ℤ)) * 2 ^ (-(t : ℤ)) * (((2 * t).choose t : ℝ) + 2 * (-1) ^ (b : ℕ))) ∧
    templateMoment t 0 t - templateMoment t 1 t = 2 * (2 * (t : ℝ)) ^ (1 - (t : ℤ)) ∧
    0 < 2 * (2 * (t : ℝ)) ^ (1 - (t : ℤ)) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  refine ⟨?_, fun b _ _ hk => moment_lt b hk, fun b => moment_eq b ht, ?_, by positivity⟩
  · intro b
    constructor
    · intro j
      apply div_nonneg _ ht'.le
      exact neg_le_iff_add_nonneg'.mp (Real.neg_one_le_cos _)
    · have h := moment_lt (k := 1) b (by omega : 1 < t)
      norm_num [templateMoment] at h
      exact h
  · rw [moment_eq 0 ht, moment_eq 1 ht, mul_zpow, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num [zpow_neg]
    ring

-- Prove2me | solution 1 for Helfgott.Farc_integral_le_book_v2
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T13:25:49.08254+00:00
-- url     : https://prove2.me/submissions/d0ea16cc-2d2f-41c1-b732-1fc693767400

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
import Theorems.hex_91.hex_40.Thm_Helfgott_Farc_pointwise_le_book_v3
import Theorems.hex_d5.hex_7f.Thm_Helfgott_sum_arcs_eq_integral_Farc_book_v2
import Theorems.hex_ce.hex_bb.Thm_Helfgott_sum_arcs_le_integral_book
import Theorems.hex_52.hex_a8.Thm_Helfgott_integrable_Farc_book
import Theorems.hex_f0.hex_1e.Thm_Helfgott_expSum_continuous_book
import Theorems.hex_a0.hex_38.Thm_Helfgott_expSum_norm_sq_circle_integral_book
open MeasureTheory Set Finset
open scoped BigOperators

open Helfgott

namespace Helfgott

lemma Farc_nonneg_b (a : ℕ → ℂ) (δ₀ R x β : ℝ) : 0 ≤ Farc a δ₀ R x β := by
  unfold Farc
  refine Finset.sum_nonneg (fun q _ => ?_)
  split
  · exact Finset.sum_nonneg (fun b _ => by positivity)
  · exact le_refl 0

lemma one_mem_filter_b {R : ℝ} (hR : 1 ≤ R) (q : ℕ) :
    1 ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Nat.Coprime r q) := by
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨le_rfl, ?_⟩, Nat.coprime_one_left q⟩
  exact (Nat.le_floor_iff (by linarith : (0:ℝ) ≤ R)).mpr (by simpa using hR)

lemma term_nonneg_b (r : ℕ) :
    0 ≤ ((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r) := by
  apply div_nonneg (sq_nonneg _)
  exact Nat.cast_nonneg _

lemma term_one_b : ((ArithmeticFunction.moebius 1 : ℝ) ^ 2) / (Nat.totient 1) = 1 := by
  simp

lemma Gq_two_pos_b {R : ℝ} (hR : 1 ≤ R) : 0 < Gq 2 R := by
  have hmem : 1 ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Nat.Coprime r 2) := one_mem_filter_b hR 2
  have hle : ((ArithmeticFunction.moebius 1 : ℝ) ^ 2) / (Nat.totient 1)
      ≤ ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Nat.Coprime r 2),
          ((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r) :=
    Finset.single_le_sum (f := fun r => ((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r))
      (fun r _ => term_nonneg_b r) hmem
  have hone : ((ArithmeticFunction.moebius 1 : ℝ) ^ 2) / (Nat.totient 1) = 1 := term_one_b
  rw [hone] at hle
  unfold Gq
  linarith


end Helfgott

open Helfgott

theorem solution {x δ₀ C : ℝ} {Q₀ : ℕ} {a : ℕ → ℂ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hsummable : Summable fun n => ‖a n‖)
    (hδ₀ : 1 ≤ δ₀) (hQ₀ : 1 ≤ (Q₀ : ℝ)) (hx : δ₀ * (Q₀ : ℝ) ^ 2 ≤ x / 2) (hx4 : 4 ≤ x)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * (Q₀ : ℝ) → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * (Q₀ : ℝ) / q →
      Gq q (2 * (Q₀ : ℝ) / (s * q)) ≤ C * Gq q (2 * √(x / (2 * δ₀)) / (s * q))) :
    ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), Farc a δ₀ ((Q₀ : ℝ)) x β
      ≤ C * ∑' n, ‖a n‖ ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hδ₀0 : 0 < δ₀ := by linarith
  have hQ₀pos : (0 : ℝ) < (Q₀ : ℝ) := by linarith
  have hQ₀sq : (1 : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by nlinarith
  have hQ₀_le_sq : (Q₀ : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by nlinarith
  have hsmall : δ₀ * (Q₀ : ℝ) ≤ x / 2 := by
    have h1 : δ₀ * (Q₀ : ℝ) ≤ δ₀ * (Q₀ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hQ₀_le_sq hδ₀0.le
    linarith
  have hδ_le : δ₀ ≤ x / 2 := by
    have h1 : δ₀ * 1 ≤ δ₀ * (Q₀ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hQ₀sq hδ₀0.le
    linarith
  have h2δ : 2 * δ₀ ≤ x := by linarith
  have hdivEq : δ₀ * (x / (2 * δ₀)) = x / 2 := by field_simp
  have hratio : (1 : ℝ) ≤ x / (2 * δ₀) := by
    rw [one_le_div₀ (by positivity : (0 : ℝ) < 2 * δ₀)]
    exact h2δ
  have hQ1 : (1 : ℝ) ≤ Real.sqrt (x / (2 * δ₀)) := by
    rw [Real.one_le_sqrt]
    exact hratio
  have hQQ : (Q₀ : ℝ) ≤ Real.sqrt (x / (2 * δ₀)) := by
    have h2 : (Q₀ : ℝ) ^ 2 ≤ x / (2 * δ₀) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc (Q₀ : ℝ) = Real.sqrt ((Q₀ : ℝ) ^ 2) := (Real.sqrt_sq hQ₀pos.le).symm
      _ ≤ Real.sqrt (x / (2 * δ₀)) := Real.sqrt_le_sqrt h2
  have hQx : Real.sqrt (x / (2 * δ₀)) ≤ Real.sqrt x := by
    apply Real.sqrt_le_sqrt
    exact div_le_self hx0.le (by linarith : (1 : ℝ) ≤ 2 * δ₀)
  have hCnn : 0 ≤ C := by
    have hEven2 : Even 2 := ⟨1, by norm_num⟩
    have h2q : ((2 : ℕ) : ℝ) ≤ 2 * (Q₀ : ℝ) := by
      push_cast
      linarith
    have hs : (1 : ℝ) ≤ 2 * (Q₀ : ℝ) / ((2 : ℕ) : ℝ) := by
      have hEq : 2 * (Q₀ : ℝ) / ((2 : ℕ) : ℝ) = (Q₀ : ℝ) := by norm_num
      rw [hEq]
      exact hQ₀
    have hkey := hC 2 (by norm_num) hEven2 h2q (1 : ℝ) (le_refl 1) hs
    have hpos1 : (0 : ℝ) < Gq 2 (2 * (Q₀ : ℝ) / ((1 : ℝ) * 2)) := by
      have h := Gq_two_pos_b (R := (Q₀ : ℝ)) hQ₀
      have hEq : 2 * (Q₀ : ℝ) / ((1 : ℝ) * 2) = (Q₀ : ℝ) := by norm_num
      rw [hEq]
      exact h
    have hpos2 : (0 : ℝ) < Gq 2 (2 * √(x / (2 * δ₀)) / ((1 : ℝ) * 2)) := by
      have h := Gq_two_pos_b (R := √(x / (2 * δ₀))) hQ1
      have hEq : 2 * √(x / (2 * δ₀)) / ((1 : ℝ) * 2) = √(x / (2 * δ₀)) := by ring_nf
      rw [hEq]
      exact h
    have hprod : (0 : ℝ) < C * Gq 2 (2 * √(x / (2 * δ₀)) / ((1 : ℝ) * 2)) := lt_of_lt_of_le hpos1 hkey
    exact (pos_of_mul_pos_left hprod hpos2.le).le
  have hpt : ∀ β, Farc a δ₀ ((Q₀ : ℝ)) x β ≤ C * Farc a δ₀ (√(x / (2 * δ₀))) x β := by
    intro β
    exact Farc_pointwise_le_book_v3 hprime hx0 hx4 hδ₀0 hQ₀ hQQ hQx hCnn hC hsummable
  have hI : ∀ R : ℝ, IntegrableOn (Farc a δ₀ R x) (Ioo (-(δ₀ * R / x)) (δ₀ * R / x)) := by
    intro R
    exact (integrable_Farc_book hsummable δ₀ R x).integrableOn
  have hIc : IntegrableOn (fun β => C * Farc a δ₀ (√(x / (2 * δ₀))) x β)
      (Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x)) :=
    ((integrable_Farc_book hsummable δ₀ (√(x / (2 * δ₀))) x).const_mul C).integrableOn
  have hstep2 : ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), Farc a δ₀ ((Q₀ : ℝ)) x β
      ≤ ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), C * Farc a δ₀ (√(x / (2 * δ₀))) x β :=
    integral_mono (hI ((Q₀ : ℝ))) hIc (fun β => hpt β)
  have hwle : δ₀ * (Q₀ : ℝ) / x ≤ δ₀ * √(x / (2 * δ₀)) / x := by
    have hpos : (0 : ℝ) ≤ δ₀ / x := div_nonneg hδ₀0.le hx0.le
    have h1 : δ₀ / x * (Q₀ : ℝ) ≤ δ₀ / x * √(x / (2 * δ₀)) := mul_le_mul_of_nonneg_left hQQ hpos
    calc δ₀ * (Q₀ : ℝ) / x = δ₀ / x * (Q₀ : ℝ) := by ring
      _ ≤ δ₀ / x * √(x / (2 * δ₀)) := h1
      _ = δ₀ * √(x / (2 * δ₀)) / x := by ring
  have hsub : Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x) ⊆
      Ioo (-(δ₀ * √(x / (2 * δ₀)) / x)) (δ₀ * √(x / (2 * δ₀)) / x) :=
    Set.Ioo_subset_Ioo (by linarith) hwle
  have hstep4 : ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), Farc a δ₀ (√(x / (2 * δ₀))) x β
      ≤ ∫ β in Ioo (-(δ₀ * √(x / (2 * δ₀)) / x)) (δ₀ * √(x / (2 * δ₀)) / x), Farc a δ₀ (√(x / (2 * δ₀))) x β :=
    setIntegral_mono_set (hI (√(x / (2 * δ₀))))
      (Filter.Eventually.of_forall (fun β => Farc_nonneg_b a δ₀ (√(x / (2 * δ₀))) x β))
      (Filter.Eventually.of_forall (fun y hy => hsub hy))
  have hEq1 : ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), Farc a δ₀ ((Q₀ : ℝ)) x β
      = ∑ q ∈ Qset ((Q₀ : ℝ)), ∑ b ∈ Bset q, ∫ α in arc δ₀ ((Q₀ : ℝ)) x q b, ‖expSum a α‖ ^ 2 :=
    (sum_arcs_eq_integral_Farc_book_v2 hx0 hδ₀0 hQ₀pos hsmall hsummable).symm
  have hQx2 : δ₀ * (√(x / (2 * δ₀))) ^ 2 ≤ x / 2 := by
    rw [Real.sq_sqrt (by positivity), hdivEq]
  have hQsmall : δ₀ * √(x / (2 * δ₀)) ≤ x / 2 := by
    have hQle : √(x / (2 * δ₀)) ≤ x / (2 * δ₀) := by
      rw [Real.sqrt_le_self_iff]
      exact Or.inr hratio
    calc δ₀ * √(x / (2 * δ₀)) ≤ δ₀ * (x / (2 * δ₀)) := mul_le_mul_of_nonneg_left hQle hδ₀0.le
      _ = x / 2 := hdivEq
  have hEq2 : ∫ β in Ioo (-(δ₀ * √(x / (2 * δ₀)) / x)) (δ₀ * √(x / (2 * δ₀)) / x), Farc a δ₀ (√(x / (2 * δ₀))) x β
      = ∑ q ∈ Qset (√(x / (2 * δ₀))), ∑ b ∈ Bset q, ∫ α in arc δ₀ (√(x / (2 * δ₀))) x q b, ‖expSum a α‖ ^ 2 :=
    (sum_arcs_eq_integral_Farc_book_v2 (R := √(x / (2 * δ₀))) hx0 hδ₀0 (by positivity) hQsmall hsummable).symm
  have hQpos : (0 : ℝ) < √(x / (2 * δ₀)) := by linarith
  have hstep2' : ∑ q ∈ Qset ((Q₀ : ℝ)), ∑ b ∈ Bset q, ∫ α in arc δ₀ ((Q₀ : ℝ)) x q b, ‖expSum a α‖ ^ 2
      ≤ ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), C * Farc a δ₀ (√(x / (2 * δ₀))) x β :=
    hEq1 ▸ hstep2
  calc ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), Farc a δ₀ ((Q₀ : ℝ)) x β
      = ∑ q ∈ Qset ((Q₀ : ℝ)), ∑ b ∈ Bset q, ∫ α in arc δ₀ ((Q₀ : ℝ)) x q b, ‖expSum a α‖ ^ 2 := hEq1
    _ ≤ ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), C * Farc a δ₀ (√(x / (2 * δ₀))) x β := hstep2'
    _ = C * ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), Farc a δ₀ (√(x / (2 * δ₀))) x β := integral_const_mul C _
    _ ≤ C * ∫ β in Ioo (-(δ₀ * √(x / (2 * δ₀)) / x)) (δ₀ * √(x / (2 * δ₀)) / x), Farc a δ₀ (√(x / (2 * δ₀))) x β :=
        mul_le_mul_of_nonneg_left hstep4 hCnn
    _ = C * ∑ q ∈ Qset (√(x / (2 * δ₀))), ∑ b ∈ Bset q, ∫ α in arc δ₀ (√(x / (2 * δ₀))) x q b, ‖expSum a α‖ ^ 2 := by
        rw [hEq2]
    _ ≤ C * ∫ α : AddCircle (1:ℝ), ‖expSum a α‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hCnn
        exact sum_arcs_le_integral_book (fun α => ‖expSum a α‖ ^ 2)
          ((expSum_continuous_book hsummable).norm.pow 2) (fun α => by positivity) hx0 hδ₀0 hQpos hQx2
    _ = C * ∑' n, ‖a n‖ ^ 2 := by rw [expSum_norm_sq_circle_integral_book hsummable]


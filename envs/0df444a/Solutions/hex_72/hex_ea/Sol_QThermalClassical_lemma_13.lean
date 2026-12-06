-- Prove2me | solution 1 for QThermalClassical.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:45:58.229634+00:00
-- url     : https://prove2.me/submissions/99722418-4f3a-47df-9eac-9e29a08b1a93

import Mathlib
import Definitions.hex_a6.hex_0d.Def_QThermalClassical_pinStep

set_option autoImplicit false

namespace QT13
open QThermalClassical

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma uS_mono {S S' : Finset Q} (h : S' ⊆ S) (C : List (PauliWord Q)) :
    (uSet S' C).card ≤ (uSet S C).card := by
  apply Finset.card_le_card
  intro x hx
  unfold uSet at *
  rw [Finset.mem_filter] at *
  obtain ⟨h1, y, hy⟩ := hx
  exact ⟨h1, y, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hy).1, h (Finset.mem_inter.1 hy).2⟩⟩

lemma uS_len (S : Finset Q) (C : List (PauliWord Q)) : (uSet S C).card ≤ C.length :=
  (Finset.card_filter_le _ _).trans (List.toFinset_card_le C)

lemma uS_append (S : Finset Q) (A B : List (PauliWord Q)) :
    (uSet S (A ++ B)).card ≤ (uSet S A).card + (uSet S B).card := by
  unfold uSet
  rw [List.toFinset_append, Finset.filter_union]
  exact Finset.card_union_le _ _

lemma uS_drop (S : Finset Q) (a : PauliWord Q) (C : List (PauliWord Q)) (ha : a ∈ uSet S C) :
    (uSet (S \ pauliSupport a) C).card + 1 ≤ (uSet S C).card := by
  have hsub : uSet (S \ pauliSupport a) C ⊆ uSet S C := by
    intro x hx
    unfold uSet at *
    rw [Finset.mem_filter] at *
    obtain ⟨h1, y, hy⟩ := hx
    exact ⟨h1, y, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hy).1,
      (Finset.mem_sdiff.1 (Finset.mem_inter.1 hy).2).1⟩⟩
  have hna : a ∉ uSet (S \ pauliSupport a) C := by
    intro hx
    unfold uSet at hx
    rw [Finset.mem_filter] at hx
    obtain ⟨_, y, hy⟩ := hx
    rw [Finset.mem_inter, Finset.mem_sdiff] at hy
    exact hy.2.2 hy.1
  have : uSet (S \ pauliSupport a) C ⊂ uSet S C :=
    (Finset.ssubset_iff_of_subset hsub).2 ⟨a, ha, hna⟩
  have := Finset.card_lt_card this
  omega

lemma qmono {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m n : ℕ} (h : m ≤ n) : q ^ n ≤ q ^ m :=
  pow_le_pow_of_le_one hq0.le hq1.le h

lemma key (q L : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hL : 6 * L / (1 - q) ≤ 1)
    (S : Finset Q) (a : PauliWord Q) (e : Monomial Q)
    (he : |e.coeff| ≤ q ^ (uSet S e.terms).card) (ha : e.coeff = 0 ∨ a ∈ uSet S e.terms)
    (o₁ o₂ : Outcome Q) (h1 : |o₁.b| ≤ L * q ^ o₁.C.length) (h2 : |o₂.b| ≤ L * q ^ o₂.C.length)
    (J : Fin 7) :
    |(resetIfZero (pinUpdate q J o₁ o₂ e)).coeff| ≤
      q ^ (uSet (S \ pauliSupport a) (resetIfZero (pinUpdate q J o₁ o₂ e)).terms).card := by
  set S' := S \ pauliSupport a with hS'
  have hp : 0 < (1 - q) / 6 := by linarith
  have hLp : L ≤ (1 - q) / 6 := by
    rw [div_le_iff₀ (by linarith)] at hL; linarith
  -- bounds on the sampled coefficients
  have hb1 : |o₁.b| / ((1 - q) / 6) ≤ q ^ o₁.C.length := by
    rw [div_le_iff₀ hp]
    calc |o₁.b| ≤ L * q ^ o₁.C.length := h1
      _ ≤ (1 - q) / 6 * q ^ o₁.C.length := mul_le_mul_of_nonneg_right hLp (pow_pos hq0 _).le
      _ = q ^ o₁.C.length * ((1 - q) / 6) := by ring
  have hb2 : |o₂.b| / ((1 - q) / 6) ≤ q ^ o₂.C.length := by
    rw [div_le_iff₀ hp]
    calc |o₂.b| ≤ L * q ^ o₂.C.length := h2
      _ ≤ (1 - q) / 6 * q ^ o₂.C.length := mul_le_mul_of_nonneg_right hLp (pow_pos hq0 _).le
      _ = q ^ o₂.C.length * ((1 - q) / 6) := by ring
  have hb2' : |o₂.b| ≤ q ^ o₂.C.length := by
    calc |o₂.b| ≤ L * q ^ o₂.C.length := h2
      _ ≤ 1 * q ^ o₂.C.length := mul_le_mul_of_nonneg_right (by linarith) (pow_pos hq0 _).le
      _ = q ^ o₂.C.length := one_mul _
  have hu := uS_mono (S := S) (S' := S') Finset.sdiff_subset e.terms
  have hl1 := uS_len S' o₁.C
  have hl2 := uS_len S' o₂.C
  have hpos : ∀ n : ℕ, 0 ≤ q ^ n := fun n => (pow_pos hq0 n).le
  unfold resetIfZero
  split_ifs with hz
  · simp [hpos]
  fin_cases J
  · -- J = 1 : (1/q) c
    simp only [pinUpdate, pJ]
    simp only [Fin.zero_eta, Fin.isValue, if_true, Fin.val_zero]
    rcases ha with h0 | ha
    · rw [h0]; simp [hpos]
    · have hd := uS_drop S a e.terms ha
      rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
      calc |e.coeff| ≤ q ^ (uSet S e.terms).card := he
        _ ≤ q ^ ((uSet S' e.terms).card + 1) := qmono hq0 hq1 hd
        _ = q ^ (uSet S' e.terms).card * q := pow_succ _ _
  · simp only [pinUpdate, pJ]
    simp only [Fin.isValue, Fin.mk_one, Fin.val_one, one_ne_zero, if_false, if_true]
    rw [abs_div, abs_of_pos hp]
    exact hb1.trans (qmono hq0 hq1 hl1)
  · simp only [pinUpdate, pJ]
    simp only [Fin.isValue, Fin.reduceFinMk, Fin.val_two, if_false, if_true]
    simp (config := { decide := true }) only [if_false, if_true]
    rw [abs_div, abs_of_pos hp]
    exact hb2.trans (qmono hq0 hq1 hl2)
  all_goals simp (config := { decide := true }) only [pinUpdate, pJ, Fin.isValue, Fin.reduceFinMk,
    if_false, if_true]
  · have hc := uS_append S' e.terms o₁.C
    have : |o₁.b * e.coeff / ((1 - q) / 6)| = |o₁.b| / ((1 - q) / 6) * |e.coeff| := by
      rw [abs_div, abs_mul, abs_of_pos hp]; ring
    rw [this]
    calc |o₁.b| / ((1 - q) / 6) * |e.coeff| ≤ q ^ o₁.C.length * q ^ (uSet S e.terms).card :=
          mul_le_mul hb1 he (abs_nonneg _) (hpos _)
      _ = q ^ (o₁.C.length + (uSet S e.terms).card) := (pow_add _ _ _).symm
      _ ≤ _ := qmono hq0 hq1 (by omega)
  · have hc := uS_append S' e.terms o₂.C
    have : |o₂.b * e.coeff / ((1 - q) / 6)| = |o₂.b| / ((1 - q) / 6) * |e.coeff| := by
      rw [abs_div, abs_mul, abs_of_pos hp]; ring
    rw [this]
    calc |o₂.b| / ((1 - q) / 6) * |e.coeff| ≤ q ^ o₂.C.length * q ^ (uSet S e.terms).card :=
          mul_le_mul hb2 he (abs_nonneg _) (hpos _)
      _ = q ^ (o₂.C.length + (uSet S e.terms).card) := (pow_add _ _ _).symm
      _ ≤ _ := qmono hq0 hq1 (by omega)
  · have hc := uS_append S' o₁.C o₂.C
    have : |o₁.b * o₂.b / ((1 - q) / 6)| = |o₁.b| / ((1 - q) / 6) * |o₂.b| := by
      rw [abs_div, abs_mul, abs_of_pos hp]; ring
    rw [this]
    calc |o₁.b| / ((1 - q) / 6) * |o₂.b| ≤ q ^ o₁.C.length * q ^ o₂.C.length :=
          mul_le_mul hb1 hb2' (abs_nonneg _) (hpos _)
      _ = q ^ (o₁.C.length + o₂.C.length) := (pow_add _ _ _).symm
      _ ≤ _ := qmono hq0 hq1 (by omega)
  · have hc := uS_append S' (e.terms ++ o₁.C) o₂.C
    have hc' := uS_append S' e.terms o₁.C
    have : |o₁.b * o₂.b * e.coeff / ((1 - q) / 6)| =
        |o₁.b| / ((1 - q) / 6) * |o₂.b| * |e.coeff| := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hp]; ring
    rw [this]
    calc |o₁.b| / ((1 - q) / 6) * |o₂.b| * |e.coeff|
          ≤ q ^ o₁.C.length * q ^ o₂.C.length * q ^ (uSet S e.terms).card :=
          mul_le_mul (mul_le_mul hb1 hb2' (abs_nonneg _) (hpos _)) he (abs_nonneg _)
            (mul_nonneg (hpos _) (hpos _))
      _ = q ^ (o₁.C.length + o₂.C.length + (uSet S e.terms).card) := by rw [pow_add, pow_add]
      _ ≤ _ := qmono hq0 hq1 (by omega)

theorem main (c : PauliWord Q → ℝ) (q L : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hL : 6 * L / (1 - q) ≤ 1) :
    (∀ (S : Finset Q) (χ : Config Q) (a : PauliWord Q), IsAdmissible c S χ a →
      ∀ o₁ o₂ : Outcome Q, |o₁.b| ≤ L * q ^ o₁.C.length → |o₂.b| ≤ L * q ^ o₂.C.length →
      ∀ J : Fin 7,
        (∀ e ∈ χ, |e.coeff| ≤ q ^ (uSet S e.terms).card) →
        ∀ e ∈ (pinStep q S χ a o₁ o₂ J).2,
          |e.coeff| ≤ q ^ (uSet (pinStep q S χ a o₁ o₂ J).1 e.terms).card) ∧
    (∀ (S : Finset Q) (χ : Config Q), (∀ e ∈ χ, |e.coeff| ≤ q ^ (uSet S e.terms).card) →
      ∀ e ∈ χ, |e.coeff| ≤ 1) := by
  refine ⟨?_, ?_⟩
  · intro S χ a ha o₁ o₂ h1 h2 J hχ e he
    have hS : (pinStep q S χ a o₁ o₂ J).1 = S \ pauliSupport a := rfl
    rw [hS]
    have hold : ∀ e ∈ χ, |e.coeff| ≤ q ^ (uSet (S \ pauliSupport a) e.terms).card := fun e he =>
      (hχ e he).trans (qmono hq0 hq1 (uS_mono Finset.sdiff_subset e.terms))
    have hfresh : |(⟨0, 1, []⟩ : Monomial Q).coeff| ≤ q ^ (uSet S (⟨0, 1, []⟩ : Monomial Q).terms).card
      ∧ ((⟨0, 1, []⟩ : Monomial Q).coeff = 0 ∨ a ∈ uSet S (⟨0, 1, []⟩ : Monomial Q).terms) := by
      refine ⟨?_, Or.inl rfl⟩
      simp only [abs_zero]
      exact (pow_pos hq0 _).le
    cases hl : χ.getLast? with
    | none =>
      simp only [pinStep, hl, List.getLast?_concat, Option.getD_some, List.dropLast_concat] at he
      rw [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hold e he
      · exact key q L hq0 hq1 hL S a _ hfresh.1 hfresh.2 o₁ o₂ h1 h2 J
    | some e0 =>
      by_cases hu : (uSet S e0.terms).Nonempty
      · simp only [pinStep, hl, if_pos hu, Option.getD_some] at he
        simp only [IsAdmissible, hl, if_pos hu] at ha
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hold e (List.mem_of_mem_dropLast he)
        · exact key q L hq0 hq1 hL S a e0 (hχ e0 (List.mem_of_getLast? hl)) (Or.inr ha)
            o₁ o₂ h1 h2 J
      · simp only [pinStep, hl, if_neg hu, List.getLast?_concat, Option.getD_some,
          List.dropLast_concat] at he
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hold e he
        · exact key q L hq0 hq1 hL S a _ hfresh.1 hfresh.2 o₁ o₂ h1 h2 J
  · intro S χ hχ e he
    exact (hχ e he).trans (pow_le_one₀ hq0.le hq1.le)

end QT13

open QThermalClassical in
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] (c : PauliWord Q → ℝ) (q L : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hL : 6 * L / (1 - q) ≤ 1) :
    (∀ (S : Finset Q) (χ : Config Q) (a : PauliWord Q), IsAdmissible c S χ a →
      ∀ o₁ o₂ : Outcome Q, |o₁.b| ≤ L * q ^ o₁.C.length → |o₂.b| ≤ L * q ^ o₂.C.length →
      ∀ J : Fin 7,
        (∀ e ∈ χ, |e.coeff| ≤ q ^ (uSet S e.terms).card) →
        ∀ e ∈ (pinStep q S χ a o₁ o₂ J).2,
          |e.coeff| ≤ q ^ (uSet (pinStep q S χ a o₁ o₂ J).1 e.terms).card) ∧
    (∀ (S : Finset Q) (χ : Config Q), (∀ e ∈ χ, |e.coeff| ≤ q ^ (uSet S e.terms).card) →
      ∀ e ∈ χ, |e.coeff| ≤ 1) :=
  QT13.main c q L hq0 hq1 hL

#print axioms solution

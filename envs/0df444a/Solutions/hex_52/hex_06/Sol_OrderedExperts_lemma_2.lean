-- Prove2me | solution 1 for OrderedExperts.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:23:35.575581+00:00
-- url     : https://prove2.me/submissions/ae098c7a-3114-4a03-8768-e19a8afd34a0

import Definitions.hex_c0.hex_46.Def_OrderedExperts_kappa
import Definitions.hex_13.hex_2f.Def_OrderedExperts_IsFloored
open Finset

open OrderedExperts

namespace OrderedExpertsAux

theorem step_log (c p : ℝ) (hc : 0 < c) (hp : 0 < p) :
    p / (c + p) ≤ Real.log (c + p) - Real.log c := by
  have h := Real.one_sub_inv_le_log_of_pos (x := (c + p) / c) (by positivity)
  rw [Real.log_div (by positivity) hc.ne'] at h
  have e : 1 - ((c + p) / c)⁻¹ = p / (c + p) := by
    rw [inv_div, eq_div_iff (by positivity), sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    ring
  rw [e] at h
  exact h

theorem upper (π : ℕ → ℝ) (b m : ℕ) (hpos : ∀ r ∈ Icc b m, 0 < π r) :
    ∀ n, b ≤ n → n ≤ m → ∑ a ∈ Ioc b n, π a / massCC π b a ≤
      Real.log (massCC π b n) - Real.log (π b) := by
  intro n hbn
  induction n, hbn using Nat.le_induction with
  | base => intro _; simp [massCC]
  | succ n hbn ih =>
    intro hn
    have ih' := ih (by omega)
    have hC : 0 < massCC π b n := by
      unfold massCC
      exact sum_pos (fun r hr => hpos r (mem_Icc.mpr ⟨(mem_Icc.mp hr).1,
        by have := (mem_Icc.mp hr).2; omega⟩)) ⟨b, mem_Icc.mpr ⟨le_rfl, hbn⟩⟩
    have hp := hpos (n + 1) (mem_Icc.mpr ⟨by omega, hn⟩)
    have hrec : massCC π b (n + 1) = massCC π b n + π (n + 1) := by
      unfold massCC
      rw [sum_Icc_succ_top (by omega)]
    rw [sum_Ioc_succ_top (by omega), hrec]
    have := step_log _ _ hC hp
    linarith

theorem lower (π : ℕ → ℝ) (b : ℕ) (hpos : ∀ r ∈ Icc 1 b, 0 < π r) :
    ∀ d k, k + d = b → 1 ≤ k → ∑ a ∈ Ico k b, π a / massCC π a b ≤
      Real.log (massCC π k b) - Real.log (π b) := by
  intro d
  induction d with
  | zero =>
    intro k hk _
    have hkb : k = b := by omega
    rw [hkb]
    simp [massCC]
  | succ d ih =>
    intro k hk hk1
    have ih' := ih (k + 1) (by omega) (by omega)
    have hC : 0 < massCC π (k + 1) b := by
      unfold massCC
      exact sum_pos (fun r hr => hpos r (mem_Icc.mpr ⟨by have := (mem_Icc.mp hr).1; omega,
        (mem_Icc.mp hr).2⟩)) ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
    have hp := hpos k (mem_Icc.mpr ⟨hk1, by omega⟩)
    have hrec : massCC π k b = massCC π (k + 1) b + π k := by
      unfold massCC
      have : Icc k b = insert k (Icc (k + 1) b) := by
        ext r
        simp only [mem_Icc, mem_insert]
        omega
      rw [this, sum_insert (by simp), add_comm]
    have hI : Ico k b = insert k (Ico (k + 1) b) := by
      ext r
      simp only [mem_Ico, mem_insert]
      omega
    rw [hI, sum_insert (by simp), hrec]
    have := step_log _ _ hC hp
    linarith

end OrderedExpertsAux

theorem solution (m : ℕ) (ξ : ℝ) (π : ℕ → ℝ) (hπ : IsFloored m ξ π) :
    (∀ b ∈ Icc 1 m, ∀ a ∈ Icc 1 m, 0 ≤ kappa m ξ π b a) ∧
    (∀ b ∈ Icc 1 m, ∑ a ∈ Icc 1 m, kappa m ξ π b a = 1) ∧
    (∀ b ∈ Icc 1 m, 1 / 2 ≤ kappa m ξ π b b) ∧
    (∀ a ∈ Icc 1 m, ∀ b ∈ Icc 1 m, a ≠ b →
      π b * kappa m ξ π b a = gamma m ξ π a b ∧ π a * kappa m ξ π a b = gamma m ξ π a b) ∧
    (∀ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, π b * kappa m ξ π b a = π a) := by
  obtain ⟨hξ0, hξ1, hfl, hsum⟩ := hπ
  have hm1 : ∀ r ∈ Icc 1 m, (1 : ℝ) ≤ m := fun r hr => by
    have := mem_Icc.mp hr
    exact_mod_cast (by omega : 1 ≤ m)
  have hπpos : ∀ r ∈ Icc 1 m, 0 < π r := fun r hr =>
    lt_of_lt_of_le (div_pos hξ0 (by linarith [hm1 r hr])) (hfl r hr)
  have hΛdef : bigLambda m ξ = 1 + Real.log (m / ξ) := rfl
  have hlog0 : ∀ r ∈ Icc 1 m, 0 ≤ Real.log (m / ξ) := fun r hr =>
    Real.log_nonneg (by rw [le_div_iff₀ hξ0]; linarith [hm1 r hr])
  have hΛ : ∀ r ∈ Icc 1 m, 0 < bigLambda m ξ := fun r hr => by
    rw [hΛdef]; linarith [hlog0 r hr]
  have hγsymm : ∀ a b, gamma m ξ π a b = gamma m ξ π b a := by
    intro a b
    unfold gamma
    rw [min_comm, max_comm]
  have hCCnn : ∀ x y, 1 ≤ x → y ≤ m → 0 ≤ massCC π x y := by
    intro x y hx hy
    unfold massCC
    exact sum_nonneg fun r hr => (hπpos r (mem_Icc.mpr ⟨by have := (mem_Icc.mp hr).1; omega,
      by have := (mem_Icc.mp hr).2; omega⟩)).le
  have hγnn : ∀ a ∈ Icc 1 m, ∀ b ∈ Icc 1 m, 0 ≤ gamma m ξ π a b := by
    intro a ha b hb
    have hΛ' := hΛ a ha
    have hπa := hπpos a ha
    have hπb := hπpos b hb
    rw [mem_Icc] at ha hb
    unfold gamma
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg hπa.le hπb.le) (hCCnn a b ha.1 hb.2))
    · rw [min_eq_right h, max_eq_left h]
      exact mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg hπb.le hπa.le) (hCCnn b a hb.1 ha.2))
  have hk : ∀ x y, x ≠ y → kappa m ξ π y x = gamma m ξ π x y / π y := by
    intro x y h
    unfold kappa
    rw [if_neg h]
  have hdiag : ∀ b, kappa m ξ π b b =
      1 - ∑ a' ∈ (Icc 1 m).erase b, gamma m ξ π a' b / π b := by
    intro b
    unfold kappa
    rw [if_pos rfl]
  have key : ∀ b ∈ Icc 1 m, ∑ a' ∈ (Icc 1 m).erase b, gamma m ξ π a' b / π b ≤ 1 / 2 := by
    intro b hb
    have hΛ' := hΛ b hb
    have hl0 := hlog0 b hb
    have hπb := hπpos b hb
    have hmr := hm1 b hb
    have hflb := hfl b hb
    rw [mem_Icc] at hb
    have hsplit : (Icc 1 m).erase b = Ico 1 b ∪ Ioc b m := by
      ext r
      simp only [mem_erase, mem_Icc, mem_union, mem_Ico, mem_Ioc]
      omega
    have hdisj : Disjoint (Ico 1 b) (Ioc b m) := by
      rw [disjoint_left]
      intro r h1 h2
      rw [mem_Ico] at h1
      rw [mem_Ioc] at h2
      omega
    have e1 : ∑ a ∈ Ico 1 b, gamma m ξ π a b / π b =
        1 / (4 * bigLambda m ξ) * ∑ a ∈ Ico 1 b, π a / massCC π a b := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      rw [mem_Ico] at ha
      unfold gamma
      rw [min_eq_left (by omega), max_eq_right (by omega), mul_div_assoc, div_right_comm,
        mul_div_cancel_right₀ _ hπb.ne']
    have e2 : ∑ a ∈ Ioc b m, gamma m ξ π a b / π b =
        1 / (4 * bigLambda m ξ) * ∑ a ∈ Ioc b m, π a / massCC π b a := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      rw [mem_Ioc] at ha
      unfold gamma
      rw [min_eq_right (by omega), max_eq_left (by omega), mul_div_assoc, div_right_comm,
        mul_div_cancel_left₀ _ hπb.ne']
    have hu := OrderedExpertsAux.upper π b m (fun r hr => hπpos r (mem_Icc.mpr
      ⟨by have := (mem_Icc.mp hr).1; omega, (mem_Icc.mp hr).2⟩)) m hb.2 le_rfl
    have hl := OrderedExpertsAux.lower π b (fun r hr => hπpos r (mem_Icc.mpr
      ⟨(mem_Icc.mp hr).1, by have := (mem_Icc.mp hr).2; omega⟩)) (b - 1) 1 (by omega) le_rfl
    have hCle1 : massCC π b m ≤ 1 := by
      rw [← hsum]
      unfold massCC
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr
        rw [mem_Icc] at hr ⊢
        omega
      · intro r hr _
        exact (hπpos r hr).le
    have hCle2 : massCC π 1 b ≤ 1 := by
      rw [← hsum]
      unfold massCC
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr
        rw [mem_Icc] at hr ⊢
        omega
      · intro r hr _
        exact (hπpos r hr).le
    have hlogC1 : Real.log (massCC π b m) ≤ 0 :=
      Real.log_nonpos (hCCnn b m hb.1 le_rfl) hCle1
    have hlogC2 : Real.log (massCC π 1 b) ≤ 0 :=
      Real.log_nonpos (hCCnn 1 b le_rfl hb.2) hCle2
    have hlogπ : -Real.log (π b) ≤ Real.log (m / ξ) := by
      have h1 : Real.log (ξ / m) ≤ Real.log (π b) :=
        Real.log_le_log (div_pos hξ0 (by linarith)) hflb
      have h2 : Real.log (ξ / m) = -Real.log (m / ξ) := by rw [← Real.log_inv, inv_div]
      linarith
    rw [hsplit, sum_union hdisj, e1, e2, ← mul_add, div_mul_eq_mul_div, one_mul,
      div_le_iff₀ (by linarith)]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb a ha
    by_cases h : a = b
    · rw [h, hdiag b]
      linarith [key b hb]
    · rw [hk a b h]
      exact div_nonneg (hγnn a ha b hb) (hπpos b hb).le
  · intro b hb
    rw [← add_sum_erase _ _ hb, hdiag b,
      sum_congr rfl (fun a ha => hk a b (ne_of_mem_erase ha))]
    ring
  · intro b hb
    rw [hdiag b]
    linarith [key b hb]
  · intro a ha b hb hab
    have hπa := hπpos a ha
    have hπb := hπpos b hb
    constructor
    · rw [hk a b hab, mul_div_assoc', mul_div_cancel_left₀ _ hπb.ne']
    · rw [hk b a (Ne.symm hab), mul_div_assoc', mul_div_cancel_left₀ _ hπa.ne', hγsymm]
  · intro a ha
    have hπa := hπpos a ha
    have hc : ∀ b ∈ (Icc 1 m).erase a, π b * kappa m ξ π b a = gamma m ξ π b a := by
      intro b hb
      have hπb := hπpos b (mem_of_mem_erase hb)
      rw [hk a b (Ne.symm (ne_of_mem_erase hb)), mul_div_assoc',
        mul_div_cancel_left₀ _ hπb.ne', hγsymm]
    rw [← add_sum_erase _ _ ha, hdiag a, sum_congr rfl hc, ← sum_div, mul_sub, mul_one,
      mul_div_assoc', mul_div_cancel_left₀ _ hπa.ne']
    ring

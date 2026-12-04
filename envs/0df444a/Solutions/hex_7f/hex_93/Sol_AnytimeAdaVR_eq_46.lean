-- Prove2me | solution 1 for AnytimeAdaVR.eq_46
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:27:33.642034+00:00
-- url     : https://prove2.me/submissions/97096bb7-79d3-4ceb-9bec-26e3e97aa984

import Mathlib
import Definitions.hex_b3.hex_d8.Def_AnytimeAdaVR_paramSeq

open AnytimeAdaVR

namespace AdaAux46

theorem geo (g : ℕ → ℕ) (s C : ℕ) (hg : ∀ n, g (s + 1 + n) * 2 ^ n ≤ C) (J : ℕ) :
    ∑ j ∈ Finset.Ioc s J, g j ≤ 2 * C := by
  have key : ∀ N, (∑ j ∈ Finset.Ioc s (s + N), g j) * 2 ^ N + 2 * C ≤ C * 2 ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp; omega
    | succ N ih =>
      rw [show s + (N + 1) = (s + N) + 1 from rfl, Finset.sum_Ioc_succ_top (by omega)]
      have h1 := hg N
      rw [show s + 1 + N = s + N + 1 by omega] at h1
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ Finset.Ioc s (s + N), g j := ⟨_, rfl⟩
      obtain ⟨G, hG⟩ : ∃ G, G = g (s + N + 1) := ⟨_, rfl⟩
      obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ N := ⟨_, rfl⟩
      rw [← hS] at ih ⊢
      rw [← hG] at h1 ⊢
      have e1 : 2 ^ (N + 1) = 2 * P := by rw [hP, pow_succ]; ring
      have e2 : 2 ^ (N + 1 + 1) = 4 * P := by rw [hP, pow_succ, pow_succ]; ring
      rw [e1] at ih ⊢
      rw [e2]
      rw [← hP] at ih h1
      nlinarith
  by_cases hJ : J ≤ s
  · rw [Finset.Ioc_eq_empty_of_le hJ]
    simp
  · obtain ⟨N, rfl⟩ : ∃ N, J = s + N := ⟨J - s, by omega⟩
    have h := key N
    have h2 : (∑ j ∈ Finset.Ioc s (s + N), g j) * 2 ^ N ≤ (2 * C) * 2 ^ N := by
      have : C * 2 ^ (N + 1) = (2 * C) * 2 ^ N := by rw [pow_succ]; ring
      omega
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)

theorem S_snd (m : ℕ → ℕ) (j : ℕ) : (paramSeq .S m (j + 1)).2 =
    if (paramSeq .S m j).2 ≤ 2 * m j then max ((paramSeq .S m j).2 / 2) 2
    else 2 * (paramSeq .S m j).2 := rfl

theorem S_chain (m : ℕ → ℕ) (s : ℕ) (hs : 2 * m s < (paramSeq .S m s).2) : ∀ n,
    (∀ i ∈ Finset.Ioo s (s + 1 + n), (paramSeq .S m i).2 ≤ 2 * m i) →
    (paramSeq .S m (s + 1 + n)).2 = 2 ∨
      (paramSeq .S m (s + 1 + n)).2 * 2 ^ n ≤ 2 * (paramSeq .S m s).2 := by
  intro n
  induction n with
  | zero =>
    intro _
    right
    have hc : ¬ (paramSeq .S m s).2 ≤ 2 * m s := by omega
    rw [show s + 1 + 0 = s + 1 from rfl, S_snd, if_neg hc]
    simp
  | succ n ih =>
    intro h
    have h1 := ih (fun i hi => h i (Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp hi).1, by
      have := (Finset.mem_Ioo.mp hi).2
      omega⟩))
    have hsucc := h (s + 1 + n) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
    rw [show s + 1 + (n + 1) = (s + 1 + n) + 1 from rfl, S_snd, if_pos hsucc]
    obtain ⟨b, hb⟩ : ∃ b, b = (paramSeq .S m (s + 1 + n)).2 := ⟨_, rfl⟩
    rw [← hb] at h1 ⊢
    rcases h1 with h1 | h1
    · left
      rw [h1]
      decide
    · rcases le_total (b / 2) 2 with h2 | h2
      · left
        exact max_eq_right h2
      · right
        rw [max_eq_left h2]
        have h3 : b / 2 * 2 ≤ b := Nat.div_mul_le_self b 2
        calc b / 2 * 2 ^ (n + 1) = (b / 2 * 2) * 2 ^ n := by rw [pow_succ]; ring
          _ ≤ b * 2 ^ n := Nat.mul_le_mul_right _ h3
          _ ≤ _ := h1

theorem M_snd (m : ℕ → ℕ) (j : ℕ) : (paramSeq .M m (j + 1)).2 =
    if (paramSeq .M m j).2 ≤ 2 * m j then max ((paramSeq .M m j).2 / 4) 2
    else 4 * (paramSeq .M m j).2 := rfl

theorem M_chain (m : ℕ → ℕ) (s : ℕ) (hs : 2 * m s < (paramSeq .M m s).2) : ∀ n,
    (∀ i ∈ Finset.Ioo s (s + 1 + n), (paramSeq .M m i).2 ≤ 2 * m i) →
    (paramSeq .M m (s + 1 + n)).2 = 2 ∨
      (paramSeq .M m (s + 1 + n)).2 * 4 ^ n ≤ 4 * (paramSeq .M m s).2 := by
  intro n
  induction n with
  | zero =>
    intro _
    right
    have hc : ¬ (paramSeq .M m s).2 ≤ 2 * m s := by omega
    rw [show s + 1 + 0 = s + 1 from rfl, M_snd, if_neg hc]
    simp
  | succ n ih =>
    intro h
    have h1 := ih (fun i hi => h i (Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp hi).1, by
      have := (Finset.mem_Ioo.mp hi).2
      omega⟩))
    have hsucc := h (s + 1 + n) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
    rw [show s + 1 + (n + 1) = (s + 1 + n) + 1 from rfl, M_snd, if_pos hsucc]
    obtain ⟨b, hb⟩ : ∃ b, b = (paramSeq .M m (s + 1 + n)).2 := ⟨_, rfl⟩
    rw [← hb] at h1 ⊢
    rcases h1 with h1 | h1
    · left
      rw [h1]
      decide
    · rcases le_total (b / 4) 2 with h2 | h2
      · left
        exact max_eq_right h2
      · right
        rw [max_eq_left h2]
        have h3 : b / 4 * 4 ≤ b := Nat.div_mul_le_self b 4
        calc b / 4 * 4 ^ (n + 1) = (b / 4 * 4) * 4 ^ n := by rw [pow_succ]; ring
          _ ≤ b * 4 ^ n := Nat.mul_le_mul_right _ h3
          _ ≤ _ := h1

end AdaAux46

theorem solution (k : SMKind) (m : ℕ → ℕ) (hm : ∀ j, m j ≤ (paramSeq k m j).2) (s : ℕ)
    (hs : 2 * m s < (paramSeq k m s).2) (J : ℕ) :
    let b : ℕ → ℕ := fun j => (paramSeq k m j).2
    let cost : ℕ → ℕ := fun j =>
      match k with
      | .S => b j
      | .M => 2 * b j - 1
    ∑ j ∈ (Finset.Ioc s J).filter (fun j => 2 < b j ∧ ∀ i ∈ Finset.Ioo s j, b i ≤ 2 * m i),
        cost j ≤ 16 * b s := by
  cases k
  · intro b cost
    rw [Finset.sum_filter]
    refine le_trans (AdaAux46.geo _ s (2 * b s) ?_ J) (by omega)
    intro n
    split_ifs with hP
    · rcases AdaAux46.S_chain m s hs n hP.2 with h | h
      · have h2 : 2 < (paramSeq .S m (s + 1 + n)).2 := hP.1
        omega
      · exact h
    · simp
  · intro b cost
    rw [Finset.sum_filter]
    refine le_trans (AdaAux46.geo _ s (8 * b s) ?_ J) (by omega)
    intro n
    split_ifs with hP
    · rcases AdaAux46.M_chain m s hs n hP.2 with h | h
      · have h2 : 2 < (paramSeq .M m (s + 1 + n)).2 := hP.1
        omega
      · have h4 : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n
        have h5 : b (s + 1 + n) * 2 ^ n ≤ b (s + 1 + n) * 4 ^ n := Nat.mul_le_mul_left _ h4
        have h6 : cost (s + 1 + n) ≤ 2 * b (s + 1 + n) := by
          show 2 * b (s + 1 + n) - 1 ≤ 2 * b (s + 1 + n)
          omega
        calc cost (s + 1 + n) * 2 ^ n ≤ (2 * b (s + 1 + n)) * 2 ^ n := Nat.mul_le_mul_right _ h6
          _ = 2 * (b (s + 1 + n) * 2 ^ n) := by ring
          _ ≤ 2 * (4 * b s) := by
            have : b (s + 1 + n) * 4 ^ n ≤ 4 * b s := h
            omega
          _ = 8 * b s := by ring
    · simp

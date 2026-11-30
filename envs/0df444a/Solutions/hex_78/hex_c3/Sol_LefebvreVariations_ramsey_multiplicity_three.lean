-- Prove2me | solution 1 for LefebvreVariations.ramsey_multiplicity_three
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T16:14:36.83529+00:00
-- url     : https://prove2.me/submissions/a6aeef39-f334-41e5-8127-fa8d3b9fb532

import Mathlib

set_option autoImplicit false

open Finset

namespace GoodAux

variable {n : ℕ} (col : Sym2 (Fin n) → Bool)

/-- `±1` on a pair according to its colour, `0` on the diagonal. -/
noncomputable def e (a b : Fin n) : ℝ :=
  if a = b then 0 else if col (Sym2.mk a b) = true then 1 else -1

theorem e_comm (a b : Fin n) : e col a b = e col b a := by
  unfold e
  by_cases h : a = b
  · subst h
    rfl
  · rw [if_neg h, if_neg (Ne.symm h), Sym2.eq_swap]

theorem e_eq_zero {a b : Fin n} (h : a = b) : e col a b = 0 := by
  unfold e
  rw [if_pos h]

theorem e_sq (a b : Fin n) : e col a b ^ 2 = if a = b then 0 else 1 := by
  unfold e
  split_ifs <;> norm_num

theorem sum_ne (a : Fin n) (k : ℝ) :
    ∑ b : Fin n, (if a = b then (0 : ℝ) else k) = ((n : ℝ) - 1) * k := by
  have h : ∀ b : Fin n, (if a = b then (0 : ℝ) else k) = k - (if a = b then k else 0) := by
    intro b
    split_ifs <;> ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem sum_e_sq (a : Fin n) : ∑ b : Fin n, e col a b ^ 2 = (n : ℝ) - 1 := by
  simp only [e_sq]
  rw [sum_ne]
  ring

/-- The sum over pairs `(b, c)` of distinct neighbours of the apex `a`. -/
theorem apex (a : Fin n) :
    ∑ b : Fin n, ∑ c : Fin n, e col a b * e col a c * e col b c ^ 2 =
      (∑ b : Fin n, e col a b) ^ 2 - ((n : ℝ) - 1) := by
  have h : ∀ b c : Fin n, e col a b * e col a c * e col b c ^ 2 =
      e col a b * e col a c - (if b = c then e col a b * e col a c else 0) := by
    intro b c
    rw [e_sq]
    split_ifs <;> ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_mul_sum, ← sum_e_sq col a, pow_two]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem inner_distinct (a b : Fin n) :
    e col a b ^ 2 * ∑ c : Fin n, e col a c ^ 2 * e col b c ^ 2 =
      if a = b then 0 else (n : ℝ) - 2 := by
  by_cases hab : a = b
  · rw [e_sq, if_pos hab, zero_mul, if_pos hab]
  · rw [e_sq, if_neg hab, one_mul, if_neg hab]
    have h : ∀ c : Fin n, e col a c ^ 2 * e col b c ^ 2 =
        1 - (if a = c then (1 : ℝ) else 0) - (if b = c then (1 : ℝ) else 0) := by
      intro c
      rw [e_sq, e_sq]
      by_cases h1 : a = c
      · by_cases h2 : b = c
        · exact absurd (h1.trans h2.symm) hab
        · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]
          ring
      · by_cases h2 : b = c
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
          ring
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
          ring
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring

theorem sum_distinct :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, e col a b ^ 2 * e col a c ^ 2 * e col b c ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have h : ∀ a b : Fin n, ∑ c : Fin n, e col a b ^ 2 * e col a c ^ 2 * e col b c ^ 2 =
      if a = b then 0 else (n : ℝ) - 2 := by
    intro a b
    rw [← inner_distinct col a b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp only [h, sum_ne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The three pairs of a triple have the same colour. -/
def Mono (a b c : Fin n) : Prop :=
  (col (Sym2.mk a b) = true ∧ col (Sym2.mk a c) = true ∧ col (Sym2.mk b c) = true) ∨
    (col (Sym2.mk a b) = false ∧ col (Sym2.mk a c) = false ∧ col (Sym2.mk b c) = false)

open Classical in
theorem indicator (a b c : Fin n) :
    (if a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Mono col a b c then (1 : ℝ) else 0) =
      (e col a b ^ 2 * e col a c ^ 2 * e col b c ^ 2 + e col a b * e col a c * e col b c ^ 2 +
        e col b a * e col b c * e col a c ^ 2 + e col c a * e col c b * e col a b ^ 2) / 4 := by
  by_cases hab : a = b
  · rw [if_neg (fun h => h.1 hab), e_eq_zero col hab, e_eq_zero col hab.symm]
    ring
  by_cases hac : a = c
  · rw [if_neg (fun h => h.2.1 hac), e_eq_zero col hac, e_eq_zero col hac.symm]
    ring
  by_cases hbc : b = c
  · rw [if_neg (fun h => h.2.2.1 hbc), e_eq_zero col hbc, e_eq_zero col hbc.symm]
    ring
  rw [e_comm col b a, e_comm col c a, e_comm col c b]
  unfold e Mono
  rw [if_neg hab, if_neg hac, if_neg hbc]
  cases h1 : col (Sym2.mk a b) <;> cases h2 : col (Sym2.mk a c) <;>
    cases h3 : col (Sym2.mk b c) <;> simp [hab, hac, hbc] <;> norm_num

open Classical in
/-- The ordered triples of distinct vertices spanning a monochromatic triangle. -/
noncomputable def Pm : Finset (Fin n × Fin n × Fin n) :=
  univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ Mono col t.1 t.2.1 t.2.2

/-- Goodman's bound for ordered triples. -/
theorem card_Pm_ge : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 5) ≤ 4 * ((Pm col).card : ℝ) := by
  classical
  have hcard : ((Pm col).card : ℝ) = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Mono col a b c then (1 : ℝ) else 0) := by
    unfold Pm
    rw [Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
  have h2 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, e col a b * e col a c * e col b c ^ 2 =
      ∑ a : Fin n, ((∑ b : Fin n, e col a b) ^ 2 - ((n : ℝ) - 1)) :=
    Finset.sum_congr rfl fun a _ => apex col a
  have h3 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, e col b a * e col b c * e col a c ^ 2 =
      ∑ a : Fin n, ((∑ b : Fin n, e col a b) ^ 2 - ((n : ℝ) - 1)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => apex col b
  have h4 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, e col c a * e col c b * e col a b ^ 2 =
      ∑ a : Fin n, ((∑ b : Fin n, e col a b) ^ 2 - ((n : ℝ) - 1)) := by
    have hswap : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, e col c a * e col c b * e col a b ^ 2 =
        ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, e col c a * e col c b * e col a b ^ 2 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hswap, Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => apex col c
  have hD : 0 ≤ ∑ a : Fin n, (∑ b : Fin n, e col a b) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have hconst : ∑ _a : Fin n, ((n : ℝ) - 1) = (n : ℝ) * ((n : ℝ) - 1) := by
    simp [Finset.sum_const, Finset.card_univ]
    ring
  have hsum : 4 * ((Pm col).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) +
      3 * ∑ a : Fin n, ((∑ b : Fin n, e col a b) ^ 2 - ((n : ℝ) - 1)) := by
    rw [hcard]
    simp only [indicator]
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
    rw [sum_distinct, h2, h3, h4]
    ring
  rw [hsum, Finset.sum_sub_distrib, hconst]
  nlinarith

/-! ### From ordered triples to sets -/

/-- The family of the statement. -/
def T : Set (Finset (Fin n)) :=
  {S : Finset (Fin n) | S.card = 3 ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      col (Sym2.mk a b) = true) ∨
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      col (Sym2.mk a b) = false)}

/-- The set of vertices of an ordered triple. -/
def τ (t : Fin n × Fin n × Fin n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}

theorem mem_T_of_mem_Pm {t : Fin n × Fin n × Fin n} (ht : t ∈ Pm col) : τ t ∈ T col := by
  classical
  obtain ⟨a, b, c⟩ := t
  unfold Pm at ht
  obtain ⟨hab, hac, hbc, hm⟩ := (Finset.mem_filter.1 ht).2
  simp only at hab hac hbc hm
  rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩, ?_⟩
    intro x hx y hy hxy
    simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | assumption
      | (rw [Sym2.eq_swap]; assumption)
  · right
    intro x hx y hy hxy
    simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | assumption
      | (rw [Sym2.eq_swap]; assumption)

theorem fiber_le (S : Finset (Fin n)) : ((Pm col).filter (fun t => τ t = S)).card ≤ 6 := by
  classical
  by_cases hne : ((Pm col).filter (fun t => τ t = S)).Nonempty
  · obtain ⟨⟨a, b, c⟩, h0⟩ := hne
    obtain ⟨h0m, h0S⟩ := Finset.mem_filter.1 h0
    have hsub : (Pm col).filter (fun t => τ t = S) ⊆
        {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
      rintro ⟨a', b', c'⟩ ht
      obtain ⟨htm, htS⟩ := Finset.mem_filter.1 ht
      unfold Pm at htm
      obtain ⟨hab, hac, hbc, -⟩ := (Finset.mem_filter.1 htm).2
      simp only at hab hac hbc
      have hS : ({a', b', c'} : Finset (Fin n)) = {a, b, c} := by
        have e1 : τ (a', b', c') = S := htS
        have e2 : τ (a, b, c) = S := h0S
        simpa [τ] using e1.trans e2.symm
      have ha : a' = a ∨ a' = b ∨ a' = c := by
        have : a' ∈ ({a', b', c'} : Finset (Fin n)) := by simp
        rw [hS] at this
        simpa using this
      have hb : b' = a ∨ b' = b ∨ b' = c := by
        have : b' ∈ ({a', b', c'} : Finset (Fin n)) := by simp
        rw [hS] at this
        simpa using this
      have hc : c' = a ∨ c' = b ∨ c' = c := by
        have : c' ∈ ({a', b', c'} : Finset (Fin n)) := by simp
        rw [hS] at this
        simpa using this
      clear hS htS htm ht h0 h0m h0S
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> simp_all
    exact (Finset.card_le_card hsub).trans Finset.card_le_six
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp

theorem card_Pm_le : (Pm col).card ≤ 6 * (T col).ncard := by
  classical
  have h1 := Finset.card_le_mul_card_image (f := τ) (Pm col) 6 (fun S _ => fiber_le col S)
  have h2 : ((Pm col).image τ).card ≤ (T col).ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro S hS
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hS)
    exact mem_T_of_mem_Pm col ht
  omega

theorem succ_le_ncard : n + 1 ≤ (T col).ncard := by
  classical
  let T0 : Finset (Finset (Fin n)) := insert ∅ (Finset.univ.image fun a : Fin n => {a})
  have hcard : T0.card = n + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.card_univ, Fintype.card_fin]
    intro h
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
    exact Finset.singleton_ne_empty a ha
  have hsub : (T0 : Set (Finset (Fin n))) ⊆ T col := by
    intro S hS
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hS) with rfl | hS'
    · right
      intro a ha
      exact absurd ha (Finset.notMem_empty a)
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hS'
      right
      intro x hx y hy hxy
      rw [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  have h := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hcard] at h
  exact h

theorem six_mul_choose (n : ℕ) :
    (6 : ℝ) * (Nat.choose n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  rcases n with _ | _ | m
  · norm_num [Nat.choose]
  · norm_num [Nat.choose]
  · have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
    have h' : (m + 2).descFactorial 3 = m * ((m + 1) * (m + 2)) := by
      simp [Nat.descFactorial]
    rw [h'] at h
    have h6 : (3 : ℕ).factorial = 6 := by decide
    rw [h6] at h
    have hr : ((m * ((m + 1) * (m + 2)) : ℕ) : ℝ) = ((6 * (m + 2).choose 3 : ℕ) : ℝ) := by
      rw [h]
    push_cast at hr
    push_cast
    linarith

end GoodAux

open GoodAux in
theorem solution :
    ∀ (n : ℕ) (col : Sym2 (Fin n) → Bool),
      (1 : ℝ) / 2 ^ (Nat.choose 3 2) * Nat.choose n 3 ≤
        {S : Finset (Fin n) | S.card = 3 ∧
          (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
            col (Sym2.mk a b) = true) ∨
          (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
            col (Sym2.mk a b) = false)}.ncard := by
  intro n col
  show (1 : ℝ) / 2 ^ (Nat.choose 3 2) * Nat.choose n 3 ≤ ((T col).ncard : ℝ)
  have h8 : (2 : ℝ) ^ (Nat.choose 3 2) = 8 := by norm_num [Nat.choose]
  rw [h8]
  have hch := six_mul_choose n
  by_cases hn : n ≤ 7
  · have h1 : ((n : ℝ) + 1) ≤ ((T col).ncard : ℝ) := by exact_mod_cast succ_le_ncard col
    have h2 : (1 : ℝ) / 8 * (Nat.choose n 3 : ℝ) ≤ (n : ℝ) + 1 := by
      interval_cases n <;> norm_num [Nat.choose]
    linarith
  · have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 8 ≤ n)
    have h1 := card_Pm_ge col
    have h2 : ((Pm col).card : ℝ) ≤ 6 * ((T col).ncard : ℝ) := by exact_mod_cast card_Pm_le col
    have h3 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 8) := by
      have : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
      exact mul_nonneg this (by linarith)
    nlinarith


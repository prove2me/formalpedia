-- Prove2me | solution 1 for RevisitXor.inner_form_corr
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:29:17.623858+00:00
-- url     : https://prove2.me/submissions/df18f61c-4eb9-4733-a35e-770ec3dfd146

import Mathlib
import Definitions.hex_72.hex_c6.Def_RevisitXor_corr
import Definitions.hex_fe.hex_e2.Def_RevisitXor_mm

open RevisitXor OAI.MatchingSmoothing

lemma rx_sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma rx_sgn_one : sgn 1 = -1 := by
  unfold sgn; rw [show ZMod.val (1 : ZMod 2) = 1 from rfl]; norm_num

lemma rx_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma rx_sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases rx_cases a with rfl | rfl <;> rcases rx_cases b with rfl | rfl
  · simp [rx_sgn_zero]
  · simp [rx_sgn_zero]
  · simp [rx_sgn_zero]
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl, rx_sgn_zero, rx_sgn_one]; norm_num

lemma rx_add_eq_zero {m : ℕ} (a b : Cube m) : a + b = 0 ↔ b = a := by
  rw [add_eq_zero_iff_eq_neg, eq_comm]
  have : -b = b := funext fun i => ZMod.neg_eq_self_mod_two (b i)
  rw [this]

lemma rx_char_sum {m : ℕ} (v : Cube m) :
    ∑ x : Cube m, sgn (x ⬝ᵥ v) = if v = 0 then (2 : ℝ) ^ m else 0 := by
  have hprod : ∀ x : Cube m, sgn (x ⬝ᵥ v) = ∏ i, sgn (x i * v i) := by
    intro x
    unfold dotProduct
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp [rx_sgn_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, rx_sgn_add, ih]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i t => sgn (t * v i))]
  have hf : ∀ i, ∑ t : ZMod 2, sgn (t * v i) = if v i = 0 then 2 else 0 := by
    intro i
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide)]
    rcases rx_cases (v i) with h | h <;> rw [h]
    · simp [rx_sgn_zero]; norm_num
    · simp [rx_sgn_zero, rx_sgn_one]
  simp_rw [hf]
  split_ifs with hv
  · simp [hv]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem solution (m : ℕ) (π : Pairing (Cube m)) :
    corr (fun q : (Cube m × Cube m) × (Cube m × Cube m) => mm π q.1 + mm π q.2)
        (fun q => q.1.1 ⬝ᵥ q.2.2 + q.2.1 ⬝ᵥ q.1.2) = 1 / (2 : ℝ) ^ m := by
  unfold corr mm
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ZMod.card]
  have hsum : ∀ x y x' y' : Cube m,
      sgn (x ⬝ᵥ π.1 y + x' ⬝ᵥ π.1 y' + (x ⬝ᵥ y' + x' ⬝ᵥ y)) =
        sgn (x ⬝ᵥ (π.1 y + y')) * sgn (x' ⬝ᵥ (π.1 y' + y)) := by
    intro x y x' y'
    rw [← rx_sgn_add, dotProduct_add, dotProduct_add]
    congr 1; ring
  simp_rw [hsum]
  have key : ∀ y y' : Cube m,
      (∑ x : Cube m, sgn (x ⬝ᵥ (π.1 y + y'))) * (∑ x' : Cube m, sgn (x' ⬝ᵥ (π.1 y' + y))) =
        if y' = π.1 y then (2 : ℝ) ^ m * 2 ^ m else 0 := by
    intro y y'
    rw [rx_char_sum, rx_char_sum]
    simp only [rx_add_eq_zero]
    have : (y = π.1 y') ↔ (y' = π.1 y) := by
      rw [eq_comm, Pairing.partner_eq_iff, eq_comm]
    by_cases h : y' = π.1 y <;> simp [h, this]
  have hreorder : ∑ x : Cube m, ∑ y : Cube m, ∑ x' : Cube m, ∑ y' : Cube m,
      sgn (x ⬝ᵥ (π.1 y + y')) * sgn (x' ⬝ᵥ (π.1 y' + y)) =
      ∑ y : Cube m, ∑ y' : Cube m,
        (∑ x : Cube m, sgn (x ⬝ᵥ (π.1 y + y'))) * (∑ x' : Cube m, sgn (x' ⬝ᵥ (π.1 y' + y))) := by
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
    exact Finset.sum_comm
  rw [hreorder]
  simp_rw [key, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
  push_cast
  field_simp

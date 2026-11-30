-- Prove2me | solution 1 for SATotalCoeffLB.section_9_1_unsat
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:35:59.790449+00:00
-- url     : https://prove2.me/submissions/288f90a1-a4df-41ec-8593-448a2b066624

import Mathlib
import Definitions.hex_50.hex_4f.Def_SATotalCoeffLB_andCheck
import Definitions.hex_0f.hex_0d.Def_SATotalCoeffLB_parityCheckH
import Definitions.hex_b6.hex_08.Def_SATotalCoeffLB_QForm_eval
import Definitions.hex_b7.hex_a2.Def_SATotalCoeffLB_formOf
import Definitions.hex_74.hex_e8.Def_SATotalCoeffLB_signProd

open SATotalCoeffLB

namespace SolCUnsat

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem z2_one_add_one : (1 + 1 : ZMod 2) = 0 := by decide
theorem chi_add (a b : ZMod 2) : (-1 : ℝ) ^ ((a + b).val) = (-1) ^ a.val * (-1) ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [z2_one_add_one, ZMod.val_one]
theorem chi_eq_one (a : ZMod 2) : (-1 : ℝ) ^ (a.val) = 1 ↔ a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [ZMod.val_one] <;> norm_num
theorem chi_mul_omega (a b : ZMod 2) :
    (1 + (-1 : ℝ) ^ a.val + (-1) ^ b.val - (-1) ^ a.val * (-1) ^ b.val) / 2 = (-1) ^ (a * b).val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [ZMod.val_one] <;> norm_num
theorem chi_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℝ) ^ ((∑ i ∈ S, f i).val) = ∏ i ∈ S, (-1 : ℝ) ^ (f i).val := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]
theorem sign_bit (s : ℝ) (hs : s = 1 ∨ s = -1) : ∃ b : ZMod 2, s = (-1 : ℝ) ^ b.val := by
  rcases hs with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [ZMod.val_one]⟩

end SolCUnsat

open SolCUnsat in
theorem solution (n t : ℕ) (E : Finset (Pair n)) (H : Matrix (Fin t) E (ZMod 2))
    (s : E → ℝ) (hs : ∀ e, s e = 1 ∨ s e = -1)
    (h27 : ¬ ∃ xb : Fin n → ZMod 2, ∀ z : E → ZMod 2, H.mulVec z = 0 →
      (-1 : ℝ) ^ ((formOf E z).eval xb).val = signProd s z) :
    ¬ ∃ x : Var n t → ZMod 2,
      (∀ e : Pair n, andCheck t e x = 0) ∧ ∀ e : E, parityCheckH H s e x = 0 := by
  classical
  rintro ⟨x, hand, hpar⟩
  choose σ hσ using fun e => sign_bit (s e) (hs e)
  apply h27
  refine ⟨fun i => x (Sum.inl i), fun z hz => ?_⟩
  set xb : Fin n → ZMod 2 := fun i => x (Sum.inl i)
  set y : Pair n → ZMod 2 := fun e => x (Sum.inr (Sum.inl e))
  set tt : Fin t → ZMod 2 := fun l => x (Sum.inr (Sum.inr l))
  -- AND equations
  have hy : ∀ e : Pair n, y e = xb e.1.1 * xb e.1.2 := by
    intro e
    have h := hand e
    simp only [andCheck, omegaAND, var] at h
    rw [chi_mul_omega] at h
    have h2 : (-1 : ℝ) ^ (y e + xb e.1.1 * xb e.1.2).val = 1 := by
      rw [chi_add]; simp only [y, xb]; linarith
    have := (chi_eq_one _).1 h2
    calc y e = y e + (y e + xb e.1.1 * xb e.1.2) := by rw [this, add_zero]
      _ = xb e.1.1 * xb e.1.2 := by ring_nf; rw [show (2 : ZMod 2) = 0 from rfl]; ring
  -- parity equations
  have hfilt : ∀ e : E, ∑ l ∈ Finset.univ.filter (fun l => H l e = 1), tt l = ∑ l, H l e * tt l := by
    intro e
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rcases zmod2_cases (H l e) with h | h <;> simp [h]
  have hpy : ∀ e : E, y e.1 = σ e + ∑ l, H l e * tt l := by
    intro e
    have h := hpar e
    simp only [parityCheckH, parityCheck, var] at h
    have hp : ∏ l ∈ Finset.univ.filter (fun l => H l e = 1), (-1 : ℝ) ^ (x (Sum.inr (Sum.inr l))).val
        = (-1 : ℝ) ^ ((∑ l, H l e * tt l).val) := by
      rw [← hfilt, chi_sum]
    rw [hp, hσ e, ← chi_add, ← chi_add] at h
    have h2 : (-1 : ℝ) ^ (σ e + y e.1 + ∑ l, H l e * tt l).val = 1 := by
      simp only [y]; linarith
    have := (chi_eq_one _).1 h2
    calc y e.1 = y e.1 + (σ e + y e.1 + ∑ l, H l e * tt l) := by rw [this, add_zero]
      _ = σ e + ∑ l, H l e * tt l + (y e.1 + y e.1) := by ring
      _ = σ e + ∑ l, H l e * tt l := by rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
  -- evaluate the form
  have heval : (formOf E z).eval xb = ∑ e : E, z e * σ e := by
    have h1 : (formOf E z).eval xb = ∑ e : E, z e * y e.1 := by
      unfold QForm.eval
      rw [← Finset.sum_subset (Finset.subset_univ E)]
      · rw [← Finset.sum_coe_sort E]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        simp only [formOf, dif_pos e.2, hy, mul_assoc]
      · intro e _ he
        simp [formOf, dif_neg he]
    rw [h1]
    have h2 : ∑ e : E, z e * y e.1 = ∑ e : E, z e * σ e + ∑ l, tt l * (H.mulVec z) l := by
      simp only [hpy, mul_add, Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun e _ => by ring))
    rw [h2, hz]
    simp
  rw [heval, chi_sum]
  unfold signProd
  refine Finset.prod_congr rfl (fun e _ => ?_)
  rcases zmod2_cases (z e) with h | h <;> simp [h, hσ e]

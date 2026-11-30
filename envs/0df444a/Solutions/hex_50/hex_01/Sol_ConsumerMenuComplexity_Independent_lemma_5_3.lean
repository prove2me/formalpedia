-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:48:23.484026+00:00
-- url     : https://prove2.me/submissions/b1880fec-c354-43c9-ae45-fe10f8423216

import Mathlib
import Definitions.hex_15.hex_38.Def_ConsumerMenuComplexity_Independent_Transforms
open scoped NNReal

namespace ConsumerMenuComplexity.Independent
namespace ElemAux53

lemma uEq (M : Mechanism) (v : TypeSpace) :
    utility M v = M.q v 0 * (v 0 : ℝ) + M.q v 1 * (v 1 : ℝ) - M.s v := by
  simp [utility, MultiItemRev.BundlingOpt.buyerPayoff, Fin.sum_univ_two]

lemma oEq (o : Option) (v : TypeSpace) :
    optionUtility o v = o.1 0 * (v 0 : ℝ) + o.1 1 * (v 1 : ℝ) - o.2 := by
  simp [optionUtility, Fin.sum_univ_two]

lemma uSel (M : Mechanism) (v : TypeSpace) : utility M v = optionUtility (selected M v) v := by
  rw [uEq, oEq]; rfl

lemma projUtil (M : Mechanism) (v : TypeSpace) :
    utility (projected M) v = max (utility M (typeAt (v 0) 0)) (utility M (typeAt 0 (v 1))) := by
  rw [uEq]
  simp only [projected, projectedChoice]
  split_ifs with h
  · rw [max_eq_left h, uEq]; simp [option, typeAt]
  · push Not at h
    rw [max_eq_right h.le, uEq]; simp [option, typeAt]

end ElemAux53
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.ElemAux53

theorem solution (S : Set ConsumerMenuComplexity.Independent.Option) (M : Mechanism)
    (hS : ValidMenu S) (hchoice : Selects S M) :
    Selects (projectMenu S) (projected M) ∧
    (∀ v : TypeSpace, utility (projected M) v =
      max (utility M (typeAt (v 0) 0)) (utility M (typeAt 0 (v 1)))) ∧
    (∀ a : ℝ≥0, utility M (typeAt a 0) = utility (projected M) (typeAt a 0)) ∧
    (∀ b : ℝ≥0, utility M (typeAt 0 b) = utility (projected M) (typeAt 0 b)) := by
  have h00 : ∀ a b : ℝ≥0, utility M (typeAt 0 0) ≤ utility M (typeAt a b) := by
    intro a b
    have hmem := (hchoice (typeAt 0 0)).1
    have hle := (hchoice (typeAt a b)).2 _ hmem
    have hv := hS.2 _ hmem
    rw [uSel M (typeAt 0 0)]
    refine le_trans ?_ hle
    rw [oEq, oEq]
    simp only [typeAt, Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_zero, mul_zero,
      zero_add]
    have h0 := (hv.1 0).1; have h1 := (hv.1 1).1
    have ha : (0:ℝ) ≤ a := a.2; have hb : (0:ℝ) ≤ b := b.2
    simp only [typeAt] at h0 h1
    nlinarith [mul_nonneg h0 ha, mul_nonneg h1 hb]
  refine ⟨fun v => ⟨?_, ?_⟩, projUtil M, fun a => ?_, fun b => ?_⟩
  · simp only [selected, projected, projectedChoice]
    split_ifs
    · exact ⟨_, (hchoice _).1, Or.inl rfl⟩
    · exact ⟨_, (hchoice _).1, Or.inr rfl⟩
  · rintro o ⟨x, hx, rfl | rfl⟩
    · rw [projUtil]
      refine le_trans ?_ (le_max_left _ _)
      refine le_trans (le_of_eq ?_) ((hchoice (typeAt (v 0) 0)).2 x hx)
      rw [oEq, oEq]; simp [option, typeAt]
    · rw [projUtil]
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans (le_of_eq ?_) ((hchoice (typeAt 0 (v 1))).2 x hx)
      rw [oEq, oEq]; simp [option, typeAt]
  · rw [projUtil]
    have e1 : typeAt ((typeAt a 0) 0) 0 = typeAt a 0 := rfl
    have e2 : typeAt 0 ((typeAt a 0) 1) = typeAt 0 0 := rfl
    rw [e1, e2, max_eq_left (h00 a 0)]
  · rw [projUtil]
    have e1 : typeAt ((typeAt 0 b) 0) 0 = typeAt 0 0 := rfl
    have e2 : typeAt 0 ((typeAt 0 b) 1) = typeAt 0 b := rfl
    rw [e1, e2, max_eq_right (h00 0 b)]

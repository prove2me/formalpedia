-- Prove2me | solution 1 for PvsNP.weighted_head_graph_eq_singleton
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:25:20.508496+00:00
-- url     : https://prove2.me/submissions/94c4a463-cb53-4872-a8e2-e84e7ab8dbc6

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Function Turing.MultiTapeTM.Universal
set_option autoImplicit false

namespace PvsNP.WeightedHeadMarginal

open scoped BigOperators

/-- A Boolean weighted row with vanishing off-diagonal products is a
single head exactly when its marginal is one, in every characteristic. -/
theorem functional_iff_residuals {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (weight : ι → F) :
    (∃ head : ι, ∀ address, weight address = if address = head then 1 else 0) ↔
      (∀ address, weight address * (weight address - 1) = 0) ∧
      (∀ a b, a ≠ b → weight a * weight b = 0) ∧
      ∑ address, weight address = 1 := by
  classical
  constructor
  · rintro ⟨head, weight_eq⟩
    refine ⟨?_, ?_, ?_⟩
    · intro address
      by_cases h : address = head <;> simp [weight_eq, h]
    · intro a b distinct
      by_cases ha : a = head
      · have hb : b ≠ head := fun same => distinct (ha.trans same.symm)
        simp [weight_eq, ha, hb]
      · simp [weight_eq, ha]
    · simp [weight_eq]
  · rintro ⟨boolean, unique, total⟩
    obtain ⟨head, marked⟩ : ∃ head, weight head ≠ 0 := by
      by_contra noHead
      push Not at noHead
      simp [noHead] at total
    have head_one : weight head = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (boolean head)).resolve_left marked)
    refine ⟨head, fun address => ?_⟩
    by_cases atHead : address = head
    · rw [if_pos atHead, atHead, head_one]
    · have vanish := (mul_eq_zero.mp (unique address head atHead)).resolve_right marked
      rwa [if_neg atHead]

/-- A weighted lookup at a verified head equals the unique entry. -/
theorem lookup_eq {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (weight value : ι → F) {head : ι}
    (weight_eq : ∀ address, weight address = if address = head then 1 else 0) :
    (∑ address, weight address * value address) = value head := by
  classical
  simp only [weight_eq, ite_mul, one_mul, zero_mul]
  simp

end PvsNP.WeightedHeadMarginal

theorem solution {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (weight : ι → F) :
    (∃ head : ι, (∀ a, weight a = if a = head then 1 else 0) ∧
      ∀ value : ι → F, (∑ a, weight a * value a) = value head) ↔
    (∀ a, weight a * (weight a - 1) = 0) ∧
    (∀ a b, a ≠ b → weight a * weight b = 0) ∧ ∑ a, weight a = 1 := by
  rw [← PvsNP.WeightedHeadMarginal.functional_iff_residuals]
  constructor
  · rintro ⟨head, singleton, _⟩
    exact ⟨head, singleton⟩
  · rintro ⟨head, singleton⟩
    exact ⟨head, singleton, fun value =>
      PvsNP.WeightedHeadMarginal.lookup_eq weight value singleton⟩

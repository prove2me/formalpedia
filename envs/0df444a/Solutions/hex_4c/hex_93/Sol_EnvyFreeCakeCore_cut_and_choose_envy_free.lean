-- Prove2me | solution 1 for EnvyFreeCakeCore.cut_and_choose_envy_free
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:07:26.808055+00:00
-- url     : https://prove2.me/submissions/517315cb-823f-485b-ae92-2711ee1d8b23

import Definitions.hex_22.hex_87.Def_EnvyFreeCakeCore_86AS8D

open EnvyFreeCakeCore

theorem solution (v1A v1B v2A v2B : Int) (hcut : v1A = v1B) :
    ∃ (a1 a2 b1 b2 : Int),
      ((a1 = v1A ∧ a2 = v2B ∧ b1 = v1B ∧ b2 = v2A) ∨
       (a1 = v1B ∧ a2 = v2A ∧ b1 = v1A ∧ b2 = v2B)) ∧
      b1 ≤ a1 ∧ b2 ≤ a2 := by
  by_cases h : v2A ≤ v2B
  · exact ⟨v1A, v2B, v1B, v2A, Or.inl ⟨rfl, rfl, rfl, rfl⟩, by omega, h⟩
  · exact ⟨v1B, v2A, v1A, v2B, Or.inr ⟨rfl, rfl, rfl, rfl⟩, by omega, by omega⟩

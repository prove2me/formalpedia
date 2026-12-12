-- Prove2me | solution 1 for MindUploadingTheory.binary_counterfactual_interval_sharp
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:32:25.789603+00:00
-- url     : https://prove2.me/submissions/013afada-e861-4da3-92f3-0b8492a99819

import Definitions.hex_60.hex_0d.Def_MUT_BinaryCausalModels
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

open MindUploadingTheory

theorem solution (a b r : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    (∃ q : (Bool × Bool) → ℝ,
      IsFiniteLaw q ∧ (∑ y : Bool, q (true,y)) = a ∧
      (∑ y : Bool, q (y,true)) = b ∧ counterfactualDisagreement q = r)
    ↔ |a-b| ≤ r ∧ r ≤ min (a+b) (2-a-b) := by
  rw [abs_le, le_min_iff]
  constructor
  · rintro ⟨q, ⟨hpos, hsum⟩, hrow, hcol, hr⟩
    simp [Fintype.sum_prod_type, Fintype.sum_bool, counterfactualDisagreement] at hsum hrow hcol hr
    have h00 := hpos (false, false)
    have h01 := hpos (false, true)
    have h10 := hpos (true, false)
    have h11 := hpos (true, true)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    let q : Bool × Bool → ℝ := fun z =>
      if z.1 then (if z.2 then (a+b-r)/2 else (a-b+r)/2)
      else (if z.2 then (b-a+r)/2 else (2-a-b-r)/2)
    refine ⟨q, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro ⟨i, j⟩
      cases i <;> cases j <;> simp [q] <;> linarith
    · simp [Fintype.sum_prod_type, Fintype.sum_bool, q]
      linarith only
    · simp [Fintype.sum_bool, q]
      linarith only
    · simp [Fintype.sum_bool, q]
      linarith only
    · simp [counterfactualDisagreement, Fintype.sum_prod_type, Fintype.sum_bool, q]
      linarith only

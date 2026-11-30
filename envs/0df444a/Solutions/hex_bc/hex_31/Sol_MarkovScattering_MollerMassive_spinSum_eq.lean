-- Prove2me | solution 1 for MarkovScattering.MollerMassive.spinSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:25:25.895004+00:00
-- url     : https://prove2.me/submissions/2dea2d97-296e-4d51-af3f-23ec3f3ec434

import Definitions.hex_a9.hex_16.Def_MarkovScattering_MollerHelicityTable
open MarkovScattering.MollerMassive MarkovScattering.MollerObservables
theorem oneFlip_sq {σ κ r : ℝ} (hσ : σ ^ 2 = 1) (hκ : 0 ≤ κ) (hr : 0 < r) :
    ampOneFlip σ κ r ^ 2 = κ * (1 + κ) * (r + 1 / r - 2) := by
  unfold ampOneFlip
  have h1 : Real.sqrt (κ * (1 + κ)) ^ 2 = κ * (1 + κ) := Real.sq_sqrt (by positivity)
  have : (1 / Real.sqrt r - Real.sqrt r) ^ 2 = r + 1 / r - 2 := by
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 < x ∧ r = x ^ 2 := ⟨Real.sqrt r, Real.sqrt_pos.2 hr,
      (Real.sq_sqrt hr.le).symm⟩
    rw [Real.sqrt_sq hx.le]
    field_simp
    ring
  calc (σ * Real.sqrt (κ * (1 + κ)) * (1 / Real.sqrt r - Real.sqrt r)) ^ 2
      = σ ^ 2 * Real.sqrt (κ * (1 + κ)) ^ 2 * (1 / Real.sqrt r - Real.sqrt r) ^ 2 := by ring
    _ = _ := by rw [hσ, h1, this]; ring

theorem flipSign_sq (h : Config) : flipSign h ^ 2 = 1 := by
  obtain ⟨a, b, c, d⟩ := h
  cases a <;> cases b <;> cases c <;> cases d <;> simp [flipSign]

theorem solution {κ R r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (hR : R = r + 2 + 1 / r) :
    spinSum κ R r = (2 + κ) ^ 2 * R * (R - 3) + 4 * (1 + R) := by
  have key : ∀ h : Config, family h = .oneFlip →
      ampOneFlip (flipSign h) κ r ^ 2 = κ * (1 + κ) * (R - 4) := by
    intro h hh
    rw [oneFlip_sq (flipSign_sq h) hκ hr, hR]; ring
  unfold spinSum sumSq
  have e : ∀ h : Config, amp κ R r h ^ 2 =
      match family h with
      | .same => ampSame κ R ^ 2
      | .kept => ampKept κ r ^ 2
      | .swapped => ampSwapped κ r ^ 2
      | .double => ampDouble κ ^ 2
      | .oneFlip => κ * (1 + κ) * (R - 4) := by
    intro h
    have := key h
    unfold amp
    cases hf : family h <;> simp
    exact this hf
  simp only [e]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, family]
  simp
  have hr' : r ≠ 0 := hr.ne'
  subst hR
  unfold ampSame ampKept ampSwapped ampDouble
  field_simp
  ring

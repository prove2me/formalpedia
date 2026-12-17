-- Prove2me | solution 1 for GlobalTheory.GalLift.Assembly.norm_chi
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:46:49.821605+00:00
-- url     : https://prove2.me/submissions/0ff1d4b2-f19b-4cf4-baf7-8f5de0d7d39f

import Mathlib

open MeasureTheory IsDedekindDomain NumberField
open scoped TensorProduct InnerProductSpace
noncomputable section
variable {L : Type} [Field L] {G : Type} [Group G] [Fintype G] {C Y H : Type} [AddCommGroup Y] [Module L Y]
  [AddCommGroup H] [Module ℂ H]

theorem solution (σ : L →+* ℂ) (chi : G →* Lˣ) (g : G) : ‖σ (chi g : L)‖ = 1 := by
  have h1 : (chi g) ^ Fintype.card G = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
  have h2 : (σ (chi g : L)) ^ Fintype.card G = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, h1, Units.val_one, map_one]
  exact Complex.norm_eq_one_of_pow_eq_one h2 Fintype.card_ne_zero


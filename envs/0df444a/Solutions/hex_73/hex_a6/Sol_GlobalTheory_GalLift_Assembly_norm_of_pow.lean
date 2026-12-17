-- Prove2me | solution 1 for GlobalTheory.GalLift.Assembly.norm_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:46:39.084348+00:00
-- url     : https://prove2.me/submissions/3df30f9e-4bb6-4598-a718-225610b4632c

import Mathlib

open MeasureTheory IsDedekindDomain NumberField
open scoped TensorProduct InnerProductSpace
noncomputable section
variable {L : Type} [Field L] {G : Type} [Group G] [Fintype G] {C Y H : Type} [AddCommGroup Y] [Module L Y]
  [AddCommGroup H] [Module ℂ H]

theorem solution {a : ℂ} {m : ℕ} (hm : 0 < m) (h : a ^ m = 1) : ‖a‖ = 1 := by
  exact Complex.norm_eq_one_of_pow_eq_one h hm.ne'


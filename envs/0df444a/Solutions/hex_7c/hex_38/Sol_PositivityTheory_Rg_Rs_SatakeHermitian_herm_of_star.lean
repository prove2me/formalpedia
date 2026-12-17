-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SatakeHermitian.herm_of_star
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:46:40.245355+00:00
-- url     : https://prove2.me/submissions/dca96949-ec2e-48ab-8674-4e06e2c36355

import Mathlib

noncomputable section
open NumberField IsDedekindDomain MeasureTheory
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem solution {B : Multiset ℂˣ} (h : B.map star = B.map (·⁻¹)) : B.map (fun b => (star b)⁻¹) = B := by
  have e : B.map (fun b => (star b)⁻¹) = (B.map star).map (·⁻¹) := by rw [Multiset.map_map]; rfl
  rw [e, h, Multiset.map_map]
  simp


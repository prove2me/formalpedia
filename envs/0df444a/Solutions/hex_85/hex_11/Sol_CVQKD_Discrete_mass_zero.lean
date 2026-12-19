-- Prove2me | solution 1 for CVQKD.Discrete.mass_zero
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:32.339485+00:00
-- url     : https://prove2.me/submissions/2177dfb5-7aff-49b7-aac0-cdaa0a1eb0f2

import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator

noncomputable section

/-! Integrability and the sharp constant on the completed spectator space. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {m : ℕ}

theorem solution {G : Type*} [NormedAddCommGroup G] {x : G} (h : mass x = 0) : x = 0 := by
  have ht := le_antisymm (ENNReal.ofReal_eq_zero.mp h) (sq_nonneg ‖x‖)
  simpa using ht

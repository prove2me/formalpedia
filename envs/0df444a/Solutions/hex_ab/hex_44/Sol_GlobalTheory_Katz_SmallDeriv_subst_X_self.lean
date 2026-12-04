-- Prove2me | solution 1 for GlobalTheory.Katz.SmallDeriv.subst_X_self
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:08:19.536704+00:00
-- url     : https://prove2.me/submissions/63799716-91ce-4178-8c94-98eb9bebcbc7

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_fb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotIsUnitCoeffOfCoboundarySmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.SmallDeriv
variable {O : Type} [CommRing O] {d : ℕ}
theorem solution {σ : Type} (f : MvPowerSeries σ O) : subst (fun i => (X i : MvPowerSeries σ O)) f = f := by
  rw [← map_algebraMap_eq_subst_X]
  simp [Algebra.algebraMap_self, map_id]

-- Prove2me | solution 1 for GlobalTheory.UnitaryAvg.integral_mul_left_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:14:23.045584+00:00
-- url     : https://prove2.me/submissions/9f220259-4ae8-4d31-9535-db9b3620ac36

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_67.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSFockColumnSubstitutionUnitaryStatement
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAverageKillsFockComplementRelInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.UnitaryAvg
open MvPolynomial GlobalTheory.MinorFrame
variable {ι : Type} [Fintype ι] {K : Type} [Group K] [MeasurableSpace K] {a d : ℕ}
theorem solution (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] (F : K → ℂ)
    (hF : Measurable F) (g0 : K) : ∫ g, F (g0 * g) ∂ν = ∫ g, F g ∂ν := by
  have hmap : ν.map (g0 * ·) = ν := map_mul_left_eq_self ν g0
  have hae : AEMeasurable (g0 * ·) ν := by
    by_contra h
    have h0 := Measure.map_of_not_aemeasurable h
    rw [hmap] at h0
    exact IsProbabilityMeasure.ne_zero ν h0
  have := integral_map hae hF.aestronglyMeasurable (μ := ν)
  rw [hmap] at this
  exact this.symm

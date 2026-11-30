-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.IntS.orbit_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:34:52.856141+00:00
-- url     : https://prove2.me/submissions/6ce2330b-e587-4833-a137-2a5cb1d4d6ae

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_57.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntSOfSIntFin
import Theorems.hex_ea.hex_af.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_gN_mul_le__f00533d1c0f5
import Theorems.hex_49.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_gN_pos_of_ne
import Theorems.hex_67.hex_ac.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_gN_nonneg__e3e6e373c41d
import Theorems.hex_ba.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_UH_mul_inv
import Theorems.hex_90.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_ne_zero_of_mem_UH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.IntS
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.IntS
theorem _root_.solution (k r : ℕ) (x₀ s x : Mat k r) (hx₀ : x₀ ∈ UH (Hpk k r)) (hs : s ∈ UH (Hpk k r))
    (hx : x ∈ UH (Hpk k r)) (b : ℝ) (hb : 0 ≤ b) :
    Formalism.FourierDecayAlt.B.gN (x₀⁻¹ * (s * x)) ^ (-b) ≤
      (Formalism.FourierDecayAlt.B.gN x₀ * Formalism.FourierDecayAlt.B.gN x⁻¹) ^ b * Formalism.FourierDecayAlt.B.gN s ^ (-b) := by
  set y := x₀⁻¹ * (s * x) with hy
  have hsy : x₀ * y * x⁻¹ = s := by
    rw [hy, ← Matrix.mul_assoc x₀, UH_mul_inv hx₀, Matrix.one_mul, Matrix.mul_assoc, UH_mul_inv hx,
      Matrix.mul_one]
  have hs0 : 0 < Formalism.FourierDecayAlt.B.gN s := gN_pos_of_ne (ne_zero_of_mem_UH hs)
  have hyne : y ≠ 0 := by
    intro h
    rw [h, Matrix.mul_zero, Matrix.zero_mul] at hsy
    exact ne_zero_of_mem_UH hs hsy.symm
  have hy0 : 0 < Formalism.FourierDecayAlt.B.gN y := gN_pos_of_ne hyne
  set A := Formalism.FourierDecayAlt.B.gN x₀ * Formalism.FourierDecayAlt.B.gN x⁻¹ with hA
  have hle : Formalism.FourierDecayAlt.B.gN s ≤ A * Formalism.FourierDecayAlt.B.gN y := by
    rw [← hsy]
    calc Formalism.FourierDecayAlt.B.gN (x₀ * y * x⁻¹) ≤ Formalism.FourierDecayAlt.B.gN (x₀ * y) * Formalism.FourierDecayAlt.B.gN x⁻¹ := gN_mul_le' _ _
      _ ≤ Formalism.FourierDecayAlt.B.gN x₀ * Formalism.FourierDecayAlt.B.gN y * Formalism.FourierDecayAlt.B.gN x⁻¹ :=
          mul_le_mul_of_nonneg_right (gN_mul_le' _ _) (gN_nonneg' _)
      _ = A * Formalism.FourierDecayAlt.B.gN y := by rw [hA]; ring
  have hA0 : 0 < A := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hy0.le]
  have hpow : Formalism.FourierDecayAlt.B.gN s ^ b ≤ A ^ b * Formalism.FourierDecayAlt.B.gN y ^ b := by
    rw [← Real.mul_rpow hA0.le hy0.le]
    exact Real.rpow_le_rpow hs0.le hle hb
  have hSb : 0 < Formalism.FourierDecayAlt.B.gN s ^ b := Real.rpow_pos_of_pos hs0 b
  have hYb : 0 < Formalism.FourierDecayAlt.B.gN y ^ b := Real.rpow_pos_of_pos hy0 b
  rw [Real.rpow_neg hy0.le, Real.rpow_neg hs0.le, ← div_eq_mul_inv, le_div_iff₀ hSb,
    inv_mul_le_iff₀ hYb]
  linarith [mul_comm (A ^ b) (Formalism.FourierDecayAlt.B.gN y ^ b)]
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.IntS

-- Prove2me | solution 1 for Auto.aux_reductionDecay_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:57:50.466746+00:00
-- url     : https://prove2.me/submissions/22953a2e-55f3-4a95-b4ae-3d028109ff44

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_38.hex_60.Thm_Auto_aux_reductionDecay_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (h : ℕ) {q : ℝ} (_hq0 : 0 ≤ q) (hq : q ≤ 2) :
    Summable (fun m : Fin 2 → ℕ => gaussianExpansionWeight m *
      Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q) := by
  let G : (Fin 2 → ℕ) → ℝ := fun m => gaussianExpansionWeight m *
    ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ)
  have hG : Summable G := by
    simpa [G] using (aux_reductionDecay_sum h).1
  have hpoint (m : Fin 2 → ℕ) : gaussianExpansionWeight m *
      Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q ≤ G m := by
    have hbase : 1 ≤ (h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ) := by
      have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
      have hm0 : 0 ≤ (m 0 : ℝ) := Nat.cast_nonneg _
      have hm1 : 0 ≤ (m 1 : ℝ) := Nat.cast_nonneg _
      linarith
    dsimp [G]
    apply mul_le_mul_of_nonneg_left
      (show Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q ≤
        ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ) by
        calc
          Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q ≤
              Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase hq
          _ = ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ) :=
            Real.rpow_natCast _ _)
      (Real.rpow_nonneg (by norm_num) _)
  exact Summable.of_nonneg_of_le (fun m =>
    mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (by positivity) _)) hpoint hG
end Auto

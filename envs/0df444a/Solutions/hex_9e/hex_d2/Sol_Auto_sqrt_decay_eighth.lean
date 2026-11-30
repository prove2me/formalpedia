-- Prove2me | solution 1 for Auto.sqrt_decay_eighth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:00:25.573137+00:00
-- url     : https://prove2.me/submissions/ff554a27-d834-4ad2-b7c9-aa4bc4a6cf9d

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (h : ℕ) :
    Real.sqrt C * Real.sqrt (D * Real.rpow 2 (-(h : ℝ) / 4)) =
      Real.sqrt (C * D) * Real.rpow 2 (-(h : ℝ) / 8) := by
  let r : ℝ := Real.rpow 2 (-(h : ℝ) / 4)
  let q : ℝ := Real.rpow 2 (-(h : ℝ) / 8)
  have hr : 0 ≤ r := by
    dsimp [r]
    exact Real.rpow_nonneg (by norm_num) _
  have hq : 0 ≤ q := by
    dsimp [q]
    exact Real.rpow_nonneg (by norm_num) _
  have hq_sq : q ^ 2 = r := by
    dsimp [q, r]
    calc
      (Real.rpow 2 (-(h : ℝ) / 8)) ^ 2 =
          Real.rpow 2 ((-(h : ℝ) / 8) * (2 : ℝ)) :=
        (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (-(h : ℝ) / 8) 2).symm
      _ = Real.rpow 2 (-(h : ℝ) / 4) := by congr 1; ring
  have hleft0 : 0 ≤ Real.sqrt C * Real.sqrt (D * r) := by positivity
  have hright0 : 0 ≤ Real.sqrt (C * D) * q := by positivity
  have hleftsq : (Real.sqrt C * Real.sqrt (D * r)) ^ 2 = C * D * r := by
    rw [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt (mul_nonneg hD hr)]
    ring
  have hrightsq : (Real.sqrt (C * D) * q) ^ 2 = C * D * r := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hC hD), hq_sq]
  dsimp [r, q] at hleft0 hright0 hleftsq hrightsq ⊢
  nlinarith
end Auto

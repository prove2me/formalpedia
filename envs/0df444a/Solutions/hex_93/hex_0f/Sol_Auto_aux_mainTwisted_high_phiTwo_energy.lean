-- Prove2me | solution 1 for Auto.aux_mainTwisted_high_phiTwo_energy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:13:06.344028+00:00
-- url     : https://prove2.me/submissions/6b0a554c-159d-477c-b7f6-8982e566ade0

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_a1.hex_9e.Thm_Auto_leftBumpOne
public import Theorems.hex_03.hex_7e.Thm_Auto_aux_mainTwisted_weighted_tsum_energy_bound
public import Theorems.hex_14.hex_0f.Thm_Auto_aux_mainTwisted_rpow_inv
public import Theorems.hex_79.hex_b1.Thm_Auto_aux_mainTwisted_rpow_weighted_product_le
public import Theorems.hex_20.hex_fa.Thm_Auto_quarterHeightTsum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n)
    (J : ℕ) (hJ : 0 < J) (t : aux_scaleChain J)
    (hC : 0 ≤ C_leftBumpOne n) :
    ∑ j : Fin J, (∑' q : ℕ, eLpNorm
      (fun x ↦ twistedAverageAtScale (t.1 j.succ)
          (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ)))
          (fun i y ↦ f.1 i y) x -
        twistedAverageAtScale (t.1 j.castSucc)
          (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ)))
          (fun i y ↦ f.1 i y) x) 2 volume) ^ 2 ≤
      ENNReal.ofReal (64 * C_leftBumpOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  let a : ℕ → Fin J → ℝ≥0∞ := fun q j ↦ eLpNorm
    (fun x ↦ twistedAverageAtScale (t.1 j.succ)
        (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ)))
        (fun i y ↦ f.1 i y) x -
      twistedAverageAtScale (t.1 j.castSucc)
        (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ)))
        (fun i y ↦ f.1 i y) x) 2 volume
  let v : ℕ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (Real.rpow 2 ((q : ℝ) / 4))
  let B : ℕ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal
    (C_leftBumpOne n * Real.rpow 2 (-(((q + 1 : ℕ) : ℝ) / 2)))
  let P : ℝ≥0∞ := ENNReal.ofReal ((J : ℝ) ^ variationExponent n)
  have hv0 (q : ℕ) : v q ≠ 0 := by
    dsimp [v]
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  have hvt (q : ℕ) : v q ≠ ∞ := by
    dsimp [v]
    exact ENNReal.ofReal_ne_top
  have henergy (q : ℕ) : ∑ j, (a q j) ^ 2 ≤ B q * P := by
    have h := leftBumpOne hn b f (-((q + 1 : ℕ) : ℤ)) (by omega) J hJ t
    have hscale : ((-((q + 1 : ℕ) : ℤ) : ℝ) / 2) =
        -(((q + 1 : ℕ) : ℝ) / 2) := by
      push_cast
      ring
    simp only [Int.cast_neg] at h
    rw [hscale] at h
    simpa only [a, B, P, aux_jumpEnergy, twistedJumpEnergy] using h
  have hU : (∑' q, (v q)⁻¹) ≤ (8 : ℝ≥0∞) := by
    calc
      (∑' q, (v q)⁻¹) =
          ∑' q : ℕ, ENNReal.ofReal (Real.rpow 2 (-((q : ℝ) / 4))) := by
        apply tsum_congr
        intro q
        exact aux_mainTwisted_rpow_inv q
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 3 * 1) := by
        simpa using quarterHeightTsum 1 (by norm_num)
      _ = 8 := by norm_num
  have hV : (∑' q, v q * B q) ≤ ENNReal.ofReal (8 * C_leftBumpOne n) := by
    calc
      (∑' q, v q * B q) ≤
          ∑' q : ℕ, ENNReal.ofReal
            (C_leftBumpOne n * Real.rpow 2 (-((q : ℝ) / 4))) := by
          apply ENNReal.tsum_le_tsum
          intro q
          exact aux_mainTwisted_rpow_weighted_product_le _ hC q
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 3 * C_leftBumpOne n) :=
        quarterHeightTsum _ hC
      _ = ENNReal.ofReal (8 * C_leftBumpOne n) := by norm_num
  have hmain := aux_mainTwisted_weighted_tsum_energy_bound a v B P (8 : ℝ≥0∞)
    (ENNReal.ofReal (8 * C_leftBumpOne n)) hv0 hvt henergy hU hV
  change ∑ j : Fin J, (∑' q : ℕ, a q j) ^ 2 ≤
    ENNReal.ofReal (64 * C_leftBumpOne n) * P
  calc
    ∑ j : Fin J, (∑' q : ℕ, a q j) ^ 2 ≤
        8 * (ENNReal.ofReal (8 * C_leftBumpOne n) * P) := hmain
    _ = ENNReal.ofReal (64 * C_leftBumpOne n) * P := by
      have hcoef : (8 : ℝ≥0∞) * ENNReal.ofReal (8 * C_leftBumpOne n) =
          ENNReal.ofReal (64 * C_leftBumpOne n) := by
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
        congr 1
        ring
      rw [← mul_assoc, hcoef]
end Auto

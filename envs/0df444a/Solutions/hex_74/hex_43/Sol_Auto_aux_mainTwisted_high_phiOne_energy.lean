-- Prove2me | solution 1 for Auto.aux_mainTwisted_high_phiOne_energy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:17:23.788355+00:00
-- url     : https://prove2.me/submissions/b60383cd-672c-4727-8206-b077cd0cd4ec

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_61.hex_96.Thm_Auto_leftBump
public import Theorems.hex_03.hex_7e.Thm_Auto_aux_mainTwisted_weighted_tsum_energy_bound
public import Theorems.hex_e1.hex_96.Thm_Auto_aux_mainTwisted_halfHeightTsum
public import Theorems.hex_2a.hex_2f.Thm_Auto_aux_mainTwisted_high_dyadic_ENNReal_product
public import Theorems.hex_05.hex_72.Thm_Auto_aux_mainTwisted_inv_dyadic_ENNReal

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
    (hC : 0 ≤ C_leftBump n) :
    ∑ j : Fin J, (∑' q : ℕ, eLpNorm
      (fun x ↦ twistedAverageAtScale (t.1 j.succ)
          (windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ)))
          (fun i y ↦ f.1 i y) x -
        twistedAverageAtScale (t.1 j.castSucc)
          (windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ)))
          (fun i y ↦ f.1 i y) x) 2 volume) ^ 2 ≤
      ENNReal.ofReal (C_leftBump n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  let a : ℕ → Fin J → ℝ≥0∞ := fun q j ↦ eLpNorm
    (fun x ↦ twistedAverageAtScale (t.1 j.succ)
        (windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ)))
        (fun i y ↦ f.1 i y) x -
      twistedAverageAtScale (t.1 j.castSucc)
        (windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ)))
        (fun i y ↦ f.1 i y) x) 2 volume
  let v : ℕ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal ((2 : ℝ) ^ q)
  let B : ℕ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal
    (C_leftBump n * (2 : ℝ) ^ (-2 * ((q + 1 : ℕ) : ℤ)))
  let P : ℝ≥0∞ := ENNReal.ofReal ((J : ℝ) ^ variationExponent n)
  have hv0 (q : ℕ) : v q ≠ 0 := by
    dsimp [v]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hvt (q : ℕ) : v q ≠ ∞ := by
    dsimp [v]
    exact ENNReal.ofReal_ne_top
  have henergy (q : ℕ) : ∑ j, (a q j) ^ 2 ≤ B q * P := by
    have h := leftBump hn b f (-((q + 1 : ℕ) : ℤ)) (by omega) J hJ t
    have hpow : (2 * -((q + 1 : ℕ) : ℤ)) = -2 * ((q + 1 : ℕ) : ℤ) := by ring
    rw [hpow] at h
    simpa only [a, B, P, aux_jumpEnergy, twistedJumpEnergy] using h
  have hU : (∑' q, (v q)⁻¹) ≤ (2 : ℝ≥0∞) := by
    calc
      (∑' q, (v q)⁻¹) = ∑' q, ENNReal.ofReal ((1 / 2 : ℝ) ^ q) := by
        apply tsum_congr
        intro q
        exact aux_mainTwisted_inv_dyadic_ENNReal q
      _ ≤ ENNReal.ofReal (2 * 1) := by
        simpa using aux_mainTwisted_halfHeightTsum 1 (by norm_num)
      _ = 2 := by norm_num
  have hV : (∑' q, v q * B q) ≤ ENNReal.ofReal (C_leftBump n / 2) := by
    calc
      (∑' q, v q * B q) =
          ∑' q, ENNReal.ofReal ((C_leftBump n / 4) * (1 / 2 : ℝ) ^ q) := by
        apply tsum_congr
        intro q
        exact aux_mainTwisted_high_dyadic_ENNReal_product _ q
      _ ≤ ENNReal.ofReal (2 * (C_leftBump n / 4)) :=
        aux_mainTwisted_halfHeightTsum _ (div_nonneg hC (by norm_num))
      _ = ENNReal.ofReal (C_leftBump n / 2) := by ring_nf
  have hmain := aux_mainTwisted_weighted_tsum_energy_bound a v B P (2 : ℝ≥0∞)
    (ENNReal.ofReal (C_leftBump n / 2)) hv0 hvt henergy hU hV
  change ∑ j : Fin J, (∑' q : ℕ, a q j) ^ 2 ≤
    ENNReal.ofReal (C_leftBump n) * P
  calc
    ∑ j : Fin J, (∑' q : ℕ, a q j) ^ 2 ≤
        2 * (ENNReal.ofReal (C_leftBump n / 2) * P) := hmain
    _ = ENNReal.ofReal (C_leftBump n) * P := by
      have hcoef : (2 : ℝ≥0∞) * ENNReal.ofReal (C_leftBump n / 2) =
          ENNReal.ofReal (C_leftBump n) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      rw [← mul_assoc, hcoef]
end Auto

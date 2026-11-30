-- Prove2me | solution 1 for Auto.thetaDecay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:10:35.081259+00:00
-- url     : https://prove2.me/submissions/e19ce317-4d7a-4541-8d98-b9c3bd2aa6bb

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_a8.hex_ab.Thm_Auto_aux_thetaDecay_phi0
public import Theorems.hex_c4.hex_62.Thm_Auto_aux_thetaDecay_bracket_half

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (N : ℕ)
    (hN_one : 1 ≤ N) (hN_three : N ≤ 3) :
    ∀ u : ℝ, |windowBasedBumpFunctions.theta b u| ≤
      C_thetaDecay N * bracketBump u ^ N := by
  intro u
  have hphi := aux_thetaDecay_phi0 b N hN_one hN_three
  have hphi_u := hphi u
  have hphi_half := hphi (u / 2)
  have hbracket := aux_thetaDecay_bracket_half u
  have hBnonneg : 0 ≤ bracketBump u := by
    rw [bracketBump]
    positivity
  have hhalfPow : bracketBump (u / 2) ^ N ≤
      (2 : ℝ) ^ N * bracketBump u ^ N := by
    calc
      bracketBump (u / 2) ^ N ≤ (2 * bracketBump u) ^ N :=
        pow_le_pow_left₀ (a := bracketBump (u / 2)) (b := 2 * bracketBump u)
          (by rw [bracketBump]; positivity) hbracket N
      _ = (2 : ℝ) ^ N * bracketBump u ^ N := by rw [mul_pow]
  have hC : 0 ≤ C_uniPair := by norm_num [C_uniPair]
  have hA : 0 ≤ (2 : ℝ) ^ (N + 2) * C_uniPair := by positivity
  have hpowtwo : (2 : ℝ) ≤ 2 ^ N := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hN_one
  have hcoeff : 1 + (2 : ℝ) ^ N / 2 ≤ (2 : ℝ) ^ N := by
    nlinarith
  have hfinalcoeff :
      (2 : ℝ) ^ (N + 2) * C_uniPair *
        (1 + (2 : ℝ) ^ N / 2) * bracketBump u ^ N ≤
      C_thetaDecay N * bracketBump u ^ N := by
    rw [C_thetaDecay]
    have hBpow : 0 ≤ bracketBump u ^ N := pow_nonneg hBnonneg _
    calc
      (2 : ℝ) ^ (N + 2) * C_uniPair *
          (1 + (2 : ℝ) ^ N / 2) * bracketBump u ^ N ≤
        (2 : ℝ) ^ (N + 2) * C_uniPair * (2 : ℝ) ^ N *
          bracketBump u ^ N := by
          gcongr
      _ = (2 : ℝ) ^ (2 * N + 2) * C_uniPair * bracketBump u ^ N := by
        calc
          (2 : ℝ) ^ (N + 2) * C_uniPair * (2 : ℝ) ^ N * bracketBump u ^ N =
              ((2 : ℝ) ^ (N + 2) * (2 : ℝ) ^ N) * C_uniPair *
                bracketBump u ^ N := by ring
          _ = (2 : ℝ) ^ (2 * N + 2) * C_uniPair * bracketBump u ^ N := by
            rw [← pow_add]
            congr 3
            omega
  unfold windowBasedBumpFunctions.theta
  unfold aux_realRescaled
  have hinput : (2 : ℝ)⁻¹ * u = u / 2 := by ring
  rw [hinput]
  calc
    |b.phi0 u - (2 : ℝ)⁻¹ * b.phi0 (u / 2)| ≤
        |b.phi0 u| + |(2 : ℝ)⁻¹ * b.phi0 (u / 2)| := abs_sub _ _
    _ = |b.phi0 u| + (1 / 2 : ℝ) * |b.phi0 (u / 2)| := by
      rw [abs_mul, abs_inv]
      norm_num
    _ ≤ (2 : ℝ) ^ (N + 2) * C_uniPair * bracketBump u ^ N +
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (N + 2) * C_uniPair *
          bracketBump (u / 2) ^ N) := by
      gcongr
    _ ≤ (2 : ℝ) ^ (N + 2) * C_uniPair * bracketBump u ^ N +
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (N + 2) * C_uniPair *
          ((2 : ℝ) ^ N * bracketBump u ^ N)) := by
      gcongr
    _ = (2 : ℝ) ^ (N + 2) * C_uniPair *
        (1 + (2 : ℝ) ^ N / 2) * bracketBump u ^ N := by ring
    _ ≤ C_thetaDecay N * bracketBump u ^ N := hfinalcoeff
end Auto

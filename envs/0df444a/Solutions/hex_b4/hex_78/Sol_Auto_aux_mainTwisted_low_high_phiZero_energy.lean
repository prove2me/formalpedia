-- Prove2me | solution 1 for Auto.aux_mainTwisted_low_high_phiZero_energy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:17:26.657948+00:00
-- url     : https://prove2.me/submissions/b6b28af8-0561-45e1-b716-15be2fd6211c

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_7e.hex_79.Thm_Auto_mainBumpTwo
public import Theorems.hex_1a.hex_0d.Thm_Auto_aux_mainTwisted_weighted_finset_energy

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
    (hC : 0 ≤ C_mainBumpTwo n)
    (hhigh : ∑ j : Fin J, (∑' q : ℕ,
      aux_mainTwisted_low_jumpNorm t f.1
        (windowBasedBumpFunctions.phiZero b ((q + 1 : ℕ) : ℤ)) j) ^ 2 ≤
        ENNReal.ofReal (C_mainBumpTwo n) *
          ENNReal.ofReal ((J : ℝ) ^ variationExponent n)) :
    ∑ j : Fin J,
        (aux_mainTwisted_low_jumpNorm t f.1 (windowBasedBumpFunctions.phiZero b (-2)) j +
          aux_mainTwisted_low_jumpNorm t f.1 (windowBasedBumpFunctions.phiZero b (-1)) j +
          aux_mainTwisted_low_jumpNorm t f.1 (windowBasedBumpFunctions.phiZero b 0) j +
          ∑' q : ℕ,
            aux_mainTwisted_low_jumpNorm t f.1
              (windowBasedBumpFunctions.phiZero b ((q + 1 : ℕ) : ℤ)) j) ^ 2 ≤
      ENNReal.ofReal (64 * C_mainBumpTwo n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  let P : ℝ≥0∞ := ENNReal.ofReal ((J : ℝ) ^ variationExponent n)
  let a : Fin 4 → Fin J → ℝ≥0∞ := ![
    aux_mainTwisted_low_jumpNorm t f.1 (windowBasedBumpFunctions.phiZero b (-2)) ,
    aux_mainTwisted_low_jumpNorm t f.1 (windowBasedBumpFunctions.phiZero b (-1)) ,
    aux_mainTwisted_low_jumpNorm t f.1 (windowBasedBumpFunctions.phiZero b 0) ,
    fun j ↦ ∑' q : ℕ,
      aux_mainTwisted_low_jumpNorm t f.1
        (windowBasedBumpFunctions.phiZero b ((q + 1 : ℕ) : ℤ)) j]
  let v : Fin 4 → ℝ≥0∞ := ![(1 / 4 : ℝ≥0∞), (1 / 2 : ℝ≥0∞), 1, 1]
  let B : Fin 4 → ℝ≥0∞ := ![
    16 * ENNReal.ofReal (C_mainBumpTwo n),
    4 * ENNReal.ofReal (C_mainBumpTwo n),
    ENNReal.ofReal (C_mainBumpTwo n),
    ENNReal.ofReal (C_mainBumpTwo n)]
  have hv0 (i : Fin 4) : v i ≠ 0 := by
    fin_cases i <;> simp [v]
  have hvt (i : Fin 4) : v i ≠ ∞ := by
    fin_cases i <;> simp [v]
  have henergy (i : Fin 4) : ∑ j, (a i j) ^ 2 ≤ B i * P := by
    fin_cases i
    · have h := mainBumpTwo hn b f (-2) (by omega) J hJ t
      have h' : ∑ j, (a 0 j) ^ 2 ≤
          ENNReal.ofReal (C_mainBumpTwo n * (2 : ℝ) ^ (-2 * (-2 : ℤ))) * P := by
        simpa [a, P, aux_mainTwisted_low_jumpNorm, aux_jumpEnergy, twistedJumpEnergy] using h
      calc
        ∑ j, (a 0 j) ^ 2 ≤
            ENNReal.ofReal (C_mainBumpTwo n * (2 : ℝ) ^ (-2 * (-2 : ℤ))) * P := h'
        _ = B 0 * P := by
          rw [ENNReal.ofReal_mul hC]
          norm_num [B]
          ac_rfl
    · have h := mainBumpTwo hn b f (-1) (by omega) J hJ t
      have h' : ∑ j, (a 1 j) ^ 2 ≤
          ENNReal.ofReal (C_mainBumpTwo n * (2 : ℝ) ^ (-2 * (-1 : ℤ))) * P := by
        simpa [a, P, aux_mainTwisted_low_jumpNorm, aux_jumpEnergy, twistedJumpEnergy] using h
      calc
        ∑ j, (a 1 j) ^ 2 ≤
            ENNReal.ofReal (C_mainBumpTwo n * (2 : ℝ) ^ (-2 * (-1 : ℤ))) * P := h'
        _ = B 1 * P := by
          rw [ENNReal.ofReal_mul hC]
          norm_num [B]
          ac_rfl
    · have h := mainBumpTwo hn b f 0 (by omega) J hJ t
      simpa [a, B, P, aux_mainTwisted_low_jumpNorm, aux_jumpEnergy, twistedJumpEnergy] using h
    · simpa [a, B, P] using hhigh
  have hmain := aux_mainTwisted_weighted_finset_energy a v B P hv0 hvt henergy
  calc
    ∑ j : Fin J,
        (aux_mainTwisted_low_jumpNorm t f.1 (windowBasedBumpFunctions.phiZero b (-2)) j +
          aux_mainTwisted_low_jumpNorm t f.1 (windowBasedBumpFunctions.phiZero b (-1)) j +
          aux_mainTwisted_low_jumpNorm t f.1 (windowBasedBumpFunctions.phiZero b 0) j +
          ∑' q : ℕ,
            aux_mainTwisted_low_jumpNorm t f.1
              (windowBasedBumpFunctions.phiZero b ((q + 1 : ℕ) : ℤ)) j) ^ 2 =
        ∑ j : Fin J, (∑ i : Fin 4, a i j) ^ 2 := by
          congr 1
          funext j
          simp [a, Fin.sum_univ_succ]
          ac_rfl
    _ ≤
        (∑ i : Fin 4, (v i)⁻¹) * ((∑ i : Fin 4, v i * B i) * P) := hmain
    _ = ENNReal.ofReal (64 * C_mainBumpTwo n) * P := by
      have hinv : (∑ i : Fin 4, (v i)⁻¹) = (8 : ℝ≥0∞) := by
        norm_num [v, Fin.sum_univ_succ]
      have hB : (∑ i : Fin 4, v i * B i) =
          8 * ENNReal.ofReal (C_mainBumpTwo n) := by
        have h4 : (4 : ℝ≥0∞)⁻¹ * 4 = 1 :=
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
        have h2 : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
        have hcalc :
          (4 : ℝ≥0∞)⁻¹ * (16 * ENNReal.ofReal (C_mainBumpTwo n)) +
              (2 : ℝ≥0∞)⁻¹ * (4 * ENNReal.ofReal (C_mainBumpTwo n)) +
                (ENNReal.ofReal (C_mainBumpTwo n) + ENNReal.ofReal (C_mainBumpTwo n)) =
              8 * ENNReal.ofReal (C_mainBumpTwo n) := by
          calc
            (4 : ℝ≥0∞)⁻¹ * (16 * ENNReal.ofReal (C_mainBumpTwo n)) +
                (2 : ℝ≥0∞)⁻¹ * (4 * ENNReal.ofReal (C_mainBumpTwo n)) +
                  (ENNReal.ofReal (C_mainBumpTwo n) + ENNReal.ofReal (C_mainBumpTwo n)) =
              ((4 : ℝ≥0∞)⁻¹ * 4) * (4 * ENNReal.ofReal (C_mainBumpTwo n)) +
                ((2 : ℝ≥0∞)⁻¹ * 2) * (2 * ENNReal.ofReal (C_mainBumpTwo n)) +
                  (ENNReal.ofReal (C_mainBumpTwo n) + ENNReal.ofReal (C_mainBumpTwo n)) := by ring
            _ = 8 * ENNReal.ofReal (C_mainBumpTwo n) := by rw [h4, h2]; ring
        calc
          (∑ i : Fin 4, v i * B i) =
              (4 : ℝ≥0∞)⁻¹ * (16 * ENNReal.ofReal (C_mainBumpTwo n)) +
                (2 : ℝ≥0∞)⁻¹ * (4 * ENNReal.ofReal (C_mainBumpTwo n)) +
                  (ENNReal.ofReal (C_mainBumpTwo n) + ENNReal.ofReal (C_mainBumpTwo n)) := by
                    simp [v, B, Fin.sum_univ_succ]
                    ac_rfl
          _ = 8 * ENNReal.ofReal (C_mainBumpTwo n) := hcalc
      rw [hinv, hB, ← mul_assoc]
      rw [← mul_assoc]
      norm_num
end Auto

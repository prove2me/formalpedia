-- Prove2me | solution 1 for Auto.aux_reductionBracket_to_gaussian_estimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:53:23.691618+00:00
-- url     : https://prove2.me/submissions/68ba66e9-a70f-4ad8-b700-ff36af930a10

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_b6.hex_50.Thm_Auto_aux_reductionGaussianExpansion_pair_majorant
public import Theorems.hex_40.hex_c3.Thm_Auto_aux_reductionGaussianExpansion_pair_summable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (D : ReductionData)
    (h : ℕ) (w : aux_ReductionBracketDominationWitness (n := n) D h)
    (hC : 0 ≤ C_increaseDataBracketDomination) (j : ℤ) (v : RealPlane) :
    |reductionNKernel n D h j v| ≤
      C_increaseDataGaussianExpansion * Real.rpow 2 (-(h : ℝ) / 3) *
        ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
          ∑ b ∈ w.B, twoDimensionalGaussian
            (fun r => gaussianExpansionPair (w.scales b) m r j) (w.orientation b) v := by
  classical
  let A : ℝ := (2 : ℝ) ^ (3 : ℕ) * C_gaussianDomination ^ (2 : ℕ)
  let F : (ReductionScaleTriple D.a × Fin 8) → (Fin 2 → ℕ) → ℝ := fun b m =>
    gaussianExpansionWeight m * twoDimensionalGaussian
      (fun r => gaussianExpansionPair (w.scales b) m r j) (w.orientation b) v
  have hF (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.B) : Summable (F b) := by
    simpa [F] using aux_reductionGaussianExpansion_pair_summable (w.scales b)
      (w.scales_in_A b hb) (w.orientation b) j v
  have hslot (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.B) :
      scaledBracketBumpReal (7 / 6 : ℝ) (w.scales b 0 j) ((W (w.orientation b) v).1) *
          scaledBracketBumpReal (7 / 6 : ℝ) (w.scales b 1 j) ((W (w.orientation b) v).2) ≤
        A * ∑' m : Fin 2 → ℕ, F b m := by
    simpa [A, F] using aux_reductionGaussianExpansion_pair_majorant (w.scales b)
      (w.scales_in_A b hb) (w.orientation b) j v
  have hsum :
      ∑ b ∈ w.B,
        scaledBracketBumpReal (7 / 6 : ℝ) (w.scales b 0 j) ((W (w.orientation b) v).1) *
          scaledBracketBumpReal (7 / 6 : ℝ) (w.scales b 1 j) ((W (w.orientation b) v).2) ≤
        A * ∑' m : Fin 2 → ℕ, ∑ b ∈ w.B, F b m := by
    calc
      ∑ b ∈ w.B,
          scaledBracketBumpReal (7 / 6 : ℝ) (w.scales b 0 j) ((W (w.orientation b) v).1) *
            scaledBracketBumpReal (7 / 6 : ℝ) (w.scales b 1 j) ((W (w.orientation b) v).2) ≤
          ∑ b ∈ w.B, A * ∑' m : Fin 2 → ℕ, F b m := by
            apply Finset.sum_le_sum
            intro b hb
            exact hslot b hb
      _ = A * ∑ b ∈ w.B, ∑' m : Fin 2 → ℕ, F b m := by
            rw [Finset.mul_sum]
      _ = A * ∑' m : Fin 2 → ℕ, ∑ b ∈ w.B, F b m := by
            congr 1
            rw [Summable.tsum_finsetSum hF]
  have hsum' :
      ∑ b ∈ w.B,
        scaledBracketBumpReal (7 / 6 : ℝ) (w.scales b 0 j) ((W (w.orientation b) v).1) *
          scaledBracketBumpReal (7 / 6 : ℝ) (w.scales b 1 j) ((W (w.orientation b) v).2) ≤
        A * ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
          ∑ b ∈ w.B, twoDimensionalGaussian
            (fun r => gaussianExpansionPair (w.scales b) m r j) (w.orientation b) v := by
    calc
      ∑ b ∈ w.B,
          scaledBracketBumpReal (7 / 6 : ℝ) (w.scales b 0 j) ((W (w.orientation b) v).1) *
            scaledBracketBumpReal (7 / 6 : ℝ) (w.scales b 1 j) ((W (w.orientation b) v).2) ≤
          A * ∑' m : Fin 2 → ℕ, ∑ b ∈ w.B, F b m := hsum
      _ = A * ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
          ∑ b ∈ w.B, twoDimensionalGaussian
            (fun r => gaussianExpansionPair (w.scales b) m r j) (w.orientation b) v := by
        congr 1
        apply tsum_congr
        intro m
        dsimp [F]
        rw [Finset.mul_sum]
  have hfactor : 0 ≤ C_increaseDataBracketDomination *
      Real.rpow 2 (-(h : ℝ) / 3) :=
    mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  calc
    |reductionNKernel n D h j v| ≤
        C_increaseDataBracketDomination * Real.rpow 2 (-(h : ℝ) / 3) *
          ∑ b ∈ w.B,
            scaledBracketBumpReal (7 / 6 : ℝ) (w.scales b 0 j) ((W (w.orientation b) v).1) *
              scaledBracketBumpReal (7 / 6 : ℝ) (w.scales b 1 j) ((W (w.orientation b) v).2) :=
      w.estimate j v
    _ ≤ C_increaseDataBracketDomination * Real.rpow 2 (-(h : ℝ) / 3) *
        (A * ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
          ∑ b ∈ w.B, twoDimensionalGaussian
            (fun r => gaussianExpansionPair (w.scales b) m r j) (w.orientation b) v) :=
      mul_le_mul_of_nonneg_left hsum' hfactor
    _ = C_increaseDataGaussianExpansion * Real.rpow 2 (-(h : ℝ) / 3) *
        ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
          ∑ b ∈ w.B, twoDimensionalGaussian
            (fun r => gaussianExpansionPair (w.scales b) m r j) (w.orientation b) v := by
      unfold C_increaseDataGaussianExpansion
      dsimp [A]
      ring
end Auto

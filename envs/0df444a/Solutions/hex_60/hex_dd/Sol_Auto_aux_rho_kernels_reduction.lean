-- Prove2me | solution 1 for Auto.aux_rho_kernels_reduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:39:06.282051+00:00
-- url     : https://prove2.me/submissions/99e29195-d84d-4ece-94b6-fb4448ee7b3d

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_a5.hex_96.Thm_Auto_aux_rho_nu_mem
public import Theorems.hex_be.hex_36.Thm_Auto_aux_rho_cmean_nonneg
public import Theorems.hex_80.hex_2a.Thm_Auto_aux_rho_standard_fourScale
public import Theorems.hex_5e.hex_60.Thm_Auto_aux_rho_standard_meanFourScale
public import Theorems.hex_4b.hex_79.Thm_Auto_aux_rho_move_two_pi_out
public import Theorems.hex_0c.hex_30.Thm_Auto_aux_rho_constant_dominates_mean
public import Theorems.hex_a3.hex_54.Thm_Auto_aux_rho_constant_dominates_four
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_d9.hex_01.Thm_Auto_aux_memW0_re
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (a : ℤ → ℝ)
    (ha : SpacedSequence a) (h : ℕ) (j : ℤ) :
    MemW0 (rhoKernel n a h j) ∧
      (∀ x p : ℝ, 1 ≤ h →
        |rhoKernel n a h j (x + p) - rhoKernel n a h j x| ≤
          C_rhoKernelsReduction * min 1 ((rhoUpperScale a h j)⁻¹ * |p|) *
            (scaledBracketBumpReal 2 (rhoUpperScale a h j) (x + p) +
              scaledBracketBumpReal 2 (rhoUpperScale a h j) x)) ∧
      ∀ x : ℝ, |rhoKernel n a h j x| ≤
        C_rhoKernelsReduction *
          (scaledBracketBumpReal 2 (rhoLowerScale a h j) x +
            scaledBracketBumpReal 2 (rhoUpperScale a h j) x) := by
  cases h with
  | zero =>
      have hscales :
          2 * a (j - 1) ≤ 2 * a (j - 1) ∧
            2 * a (j - 1) ≤ a j ∧ a j ≤ a j :=
        ⟨le_rfl, by simpa using (ha (j - 1)).2, le_rfl⟩
      have hfour := aux_rho_standard_fourScale (a (j - 1)) (a j) (a (j - 1)) (a j)
        (aux_reductionNu n) (ha _).1 (ha _).1 (ha _).1 (ha _).1 hscales (aux_rho_nu_mem hn)
      refine ⟨?_, ?_, ?_⟩
      · change MemW0 (fun x =>
          (fourScaleGaussianRho
            (FourierTransform.fourier (fun y : ℝ => (standardBump y : ℂ)))
            (rhoGaussianLowerScale a 0 j) (rhoGaussianUpperScale a 0 j)
            (rhoLowerScale a 0 j) (rhoUpperScale a 0 j) (aux_reductionNu n) x).re)
        simpa [rhoGaussianLowerScale, rhoGaussianUpperScale,
          rhoLowerScale, rhoUpperScale] using aux_memW0_re hfour.1
      · intro x p hp
        omega
      · intro x
        have htarget :
            |(fourScaleGaussianRho
                (FourierTransform.fourier (fun y : ℝ => (standardBump y : ℂ)))
                (a (j - 1)) (a j) (a (j - 1)) (a j) (aux_reductionNu n) x).re| ≤
              C_rhoKernelsReduction *
                (scaledBracketBump 2 (a (j - 1)) x + scaledBracketBump 2 (a j) x) := by
          calc
            |(fourScaleGaussianRho
                (FourierTransform.fourier (fun y : ℝ => (standardBump y : ℂ)))
                (a (j - 1)) (a j) (a (j - 1)) (a j) (aux_reductionNu n) x).re| ≤
                ‖fourScaleGaussianRho
                  (FourierTransform.fourier (fun y : ℝ => (standardBump y : ℂ)))
                  (a (j - 1)) (a j) (a (j - 1)) (a j) (aux_reductionNu n) x‖ :=
              Complex.abs_re_le_norm _
            _ ≤ (2 : ℝ) ^ 18 * C_fourScaleGaussianKernel 2 *
                (scaledBracketBump 2 (a (j - 1)) x + scaledBracketBump 2 (a j) x) :=
              hfour.2 x
            _ ≤ C_rhoKernelsReduction *
                (scaledBracketBump 2 (a (j - 1)) x + scaledBracketBump 2 (a j) x) :=
              mul_le_mul_of_nonneg_right aux_rho_constant_dominates_four
                (add_nonneg
                  (aux_scaledBracketBump_nonneg 2 (ha (j - 1)).1 x)
                  (aux_scaledBracketBump_nonneg 2 (ha j).1 x))
        simpa [rhoKernel, rhoGaussianLowerScale, rhoGaussianUpperScale,
          rhoLowerScale, rhoUpperScale, aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
          using htarget
  | succ k =>
      let muMinus : ℝ := (2 : ℝ) ^ (Nat.succ k) * a (j - 1)
      let muPlus : ℝ := (2 : ℝ) ^ (Nat.succ k) * a j
      let lambdaMinus : ℝ := (2 : ℝ) ^ k * a j
      let lambdaPlus : ℝ := (2 : ℝ) ^ (Nat.succ k) * a j
      let R : ℝ → ℂ := fourScaleGaussianRho
        (FourierTransform.fourier (fun y : ℝ => (standardBump y : ℂ)))
        muMinus muPlus lambdaMinus lambdaPlus (aux_reductionNu n)
      have hpow : (2 : ℝ) ^ (Nat.succ k) = 2 * (2 : ℝ) ^ k := by
        rw [pow_succ]
        ring
      have hmuMinus : 0 < muMinus := by
        dsimp [muMinus]
        exact mul_pos (by positivity) (ha (j - 1)).1
      have hmuPlus : 0 < muPlus := by
        dsimp [muPlus]
        exact mul_pos (by positivity) (ha j).1
      have hlambdaMinus : 0 < lambdaMinus := by
        dsimp [lambdaMinus]
        exact mul_pos (by positivity) (ha j).1
      have hlambdaPlus : 0 < lambdaPlus := by
        dsimp [lambdaPlus]
        exact mul_pos (by positivity) (ha j).1
      have hscales :
          2 * muMinus ≤ 2 * lambdaMinus ∧ 2 * lambdaMinus ≤ lambdaPlus ∧
            lambdaPlus ≤ muPlus := by
        refine ⟨?_, ?_, le_rfl⟩
        · dsimp [muMinus, lambdaMinus]
          calc
            2 * ((2 : ℝ) ^ (Nat.succ k) * a (j - 1)) =
                (2 * (2 : ℝ) ^ k) * (2 * a (j - 1)) := by rw [hpow]; ring
            _ ≤ (2 * (2 : ℝ) ^ k) * a j :=
              mul_le_mul_of_nonneg_left (by simpa using (ha (j - 1)).2) (by positivity)
            _ = 2 * ((2 : ℝ) ^ k * a j) := by ring
        · dsimp [lambdaMinus, lambdaPlus]
          apply le_of_eq
          rw [hpow]
          ring
      have hlambdaEq : lambdaPlus = 2 * lambdaMinus := by
        dsimp [lambdaPlus, lambdaMinus]
        rw [hpow]
        ring
      have hfour := aux_rho_standard_fourScale muMinus muPlus lambdaMinus lambdaPlus
        (aux_reductionNu n) hmuMinus hmuPlus hlambdaMinus hlambdaPlus hscales (aux_rho_nu_mem hn)
      have hmean := aux_rho_standard_meanFourScale muMinus muPlus lambdaMinus lambdaPlus
        (aux_reductionNu n) hmuMinus hmuPlus hlambdaMinus hlambdaPlus hscales hlambdaEq
          (aux_rho_nu_mem hn)
      have hfourR : MemW0 R ∧ ∀ x : ℝ, ‖R x‖ ≤
          (2 : ℝ) ^ 18 * C_fourScaleGaussianKernel 2 *
            (scaledBracketBump 2 lambdaMinus x + scaledBracketBump 2 lambdaPlus x) := by
        simpa [R] using hfour
      have hmeanR : MemW0 R ∧ ∀ x y : ℝ, ‖R (x + y) - R x‖ ≤
          (2 : ℝ) ^ 18 * C_meanFourScaleGaussianKernel 2 *
            min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
              (scaledBracketBump 2 lambdaPlus (x + y) +
                scaledBracketBump 2 lambdaPlus x) := by
        simpa [R] using hmean
      refine ⟨?_, ?_, ?_⟩
      · change MemW0 (fun x =>
          (fourScaleGaussianRho
            (FourierTransform.fourier (fun y : ℝ => (standardBump y : ℂ)))
            (rhoGaussianLowerScale a (Nat.succ k) j)
            (rhoGaussianUpperScale a (Nat.succ k) j)
            (rhoLowerScale a (Nat.succ k) j)
            (rhoUpperScale a (Nat.succ k) j) (aux_reductionNu n) x).re)
        simpa [R, muMinus, muPlus, lambdaMinus, lambdaPlus,
          rhoGaussianLowerScale, rhoGaussianUpperScale, rhoLowerScale, rhoUpperScale]
          using aux_memW0_re hmeanR.1
      · intro x p _
        have hA : 0 ≤ (2 : ℝ) ^ 18 * C_meanFourScaleGaussianKernel 2 :=
          mul_nonneg (by positivity) (aux_rho_cmean_nonneg 2)
        have hB : 0 ≤ scaledBracketBump 2 lambdaPlus (x + p) +
            scaledBracketBump 2 lambdaPlus x :=
          add_nonneg (aux_scaledBracketBump_nonneg 2 hlambdaPlus (x + p))
            (aux_scaledBracketBump_nonneg 2 hlambdaPlus x)
        have hmin : 0 ≤ min 1 (lambdaPlus⁻¹ * |p|) :=
          le_min (by norm_num) (mul_nonneg (inv_nonneg.mpr hlambdaPlus.le) (abs_nonneg _))
        have htarget : |(R (x + p)).re - (R x).re| ≤
            C_rhoKernelsReduction * min 1 (lambdaPlus⁻¹ * |p|) *
              (scaledBracketBump 2 lambdaPlus (x + p) +
                scaledBracketBump 2 lambdaPlus x) := by
          calc
            |(R (x + p)).re - (R x).re| = |(R (x + p) - R x).re| := by simp
            _ ≤ ‖R (x + p) - R x‖ := Complex.abs_re_le_norm _
            _ ≤ (2 : ℝ) ^ 18 * C_meanFourScaleGaussianKernel 2 *
                min 1 (2 * Real.pi * lambdaPlus⁻¹ * |p|) *
                  (scaledBracketBump 2 lambdaPlus (x + p) +
                    scaledBracketBump 2 lambdaPlus x) := hmeanR.2 x p
            _ ≤ (2 * Real.pi * ((2 : ℝ) ^ 18 * C_meanFourScaleGaussianKernel 2)) *
                min 1 (lambdaPlus⁻¹ * |p|) *
                  (scaledBracketBump 2 lambdaPlus (x + p) +
                    scaledBracketBump 2 lambdaPlus x) :=
              aux_rho_move_two_pi_out hA hlambdaPlus hB
            _ = (2 * Real.pi * ((2 : ℝ) ^ 18 * C_meanFourScaleGaussianKernel 2)) *
                (min 1 (lambdaPlus⁻¹ * |p|) *
                  (scaledBracketBump 2 lambdaPlus (x + p) +
                    scaledBracketBump 2 lambdaPlus x)) := by ring
            _ ≤ C_rhoKernelsReduction *
                (min 1 (lambdaPlus⁻¹ * |p|) *
                  (scaledBracketBump 2 lambdaPlus (x + p) +
                    scaledBracketBump 2 lambdaPlus x)) :=
              mul_le_mul_of_nonneg_right aux_rho_constant_dominates_mean
                (mul_nonneg hmin hB)
            _ = C_rhoKernelsReduction * min 1 (lambdaPlus⁻¹ * |p|) *
                (scaledBracketBump 2 lambdaPlus (x + p) +
                  scaledBracketBump 2 lambdaPlus x) := by ring
        simpa [R, muMinus, muPlus, lambdaMinus, lambdaPlus, rhoKernel,
          rhoGaussianLowerScale, rhoGaussianUpperScale, rhoLowerScale, rhoUpperScale,
          aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq] using htarget
      · intro x
        have htarget : |(R x).re| ≤ C_rhoKernelsReduction *
            (scaledBracketBump 2 lambdaMinus x + scaledBracketBump 2 lambdaPlus x) := by
          calc
            |(R x).re| ≤ ‖R x‖ := Complex.abs_re_le_norm _
            _ ≤ (2 : ℝ) ^ 18 * C_fourScaleGaussianKernel 2 *
                (scaledBracketBump 2 lambdaMinus x + scaledBracketBump 2 lambdaPlus x) :=
              hfourR.2 x
            _ ≤ C_rhoKernelsReduction *
                (scaledBracketBump 2 lambdaMinus x + scaledBracketBump 2 lambdaPlus x) :=
              mul_le_mul_of_nonneg_right aux_rho_constant_dominates_four
                (add_nonneg (aux_scaledBracketBump_nonneg 2 hlambdaMinus x)
                  (aux_scaledBracketBump_nonneg 2 hlambdaPlus x))
        simpa [R, muMinus, muPlus, lambdaMinus, lambdaPlus, rhoKernel,
          rhoGaussianLowerScale, rhoGaussianUpperScale, rhoLowerScale, rhoUpperScale,
          aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq] using htarget
end Auto

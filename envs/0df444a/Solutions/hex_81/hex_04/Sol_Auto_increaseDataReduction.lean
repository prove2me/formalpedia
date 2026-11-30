-- Prove2me | solution 1 for Auto.increaseDataReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:55:03.761299+00:00
-- url     : https://prove2.me/submissions/8d247bfa-4bd2-417e-b3bd-1d30dee85577

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_e0.hex_8e.Thm_Auto_increaseDataGaussianExpansion
public import Theorems.hex_b5.hex_5d.Thm_Auto_aux_reductionBase_apply
public import Theorems.hex_bf.hex_eb.Thm_Auto_aux_reductionBase_memW0
public import Theorems.hex_5e.hex_25.Thm_Auto_aux_reductionBase_nonneg
public import Theorems.hex_94.hex_c7.Thm_Auto_aux_reductionGaussianTerm_memW0
public import Theorems.hex_2c.hex_f7.Thm_Auto_aux_reductionGaussianTerm_nonneg
public import Theorems.hex_9e.hex_5a.Thm_Auto_aux_reductionGaussianTerm_summable
public import Theorems.hex_c5.hex_60.Thm_Auto_aux_reduction_partial_bound
public import Theorems.hex_fd.hex_3f.Thm_Auto_aux_kernelSequenceSeminorm_tensorSquareExtension_le_of_base_majorant
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A
public import Theorems.hex_35.hex_a2.Thm_Auto_squareRootGaussianDifference_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData) (h : ℕ) :
    kernelSequenceSeminorm n 2 (by omega) hn
      (fun j => reductionMajorantKernel n D h j) ≤
      ENNReal.ofReal (C_increaseDataReduction * Real.rpow 2 (-(h : ℝ) / 4)) := by
  classical
  rcases increaseDataGaussianExpansion hn D h with ⟨w⟩
  let M : ℤ → MKernel 1 := aux_reductionBase n D h
  let G : ℕ → ℤ → MKernel 1 := aux_reductionGaussianTerm D h w
  let phi : ℤ → ℝ → ℝ := reductionSigma D h
  let A : ℝ≥0∞ := ENNReal.ofReal
    (C_increaseDataReduction * Real.rpow 2 (-(h : ℝ) / 4))
  have hM (j : ℤ) : MemW0 (M j) := by
    exact aux_reductionBase_memW0 hn D h j
  have hM_nonneg (j : ℤ) (x : RealVector 1 × RealVector 1) : 0 ≤ M j x := by
    exact aux_reductionBase_nonneg n D h j x
  have hG (N : ℕ) (j : ℤ) : MemW0 (G N j) := by
    exact aux_reductionGaussianTerm_memW0 D h w N j
  have hG_nonneg (N : ℕ) (j : ℤ) (x : RealVector 1 × RealVector 1) : 0 ≤ G N j x := by
    exact aux_reductionGaussianTerm_nonneg D h w N j x
  have hG_sum (j : ℤ) (x : RealVector 1 × RealVector 1) :
      Summable (fun N => G N j x) := by
    exact aux_reductionGaussianTerm_summable D h w j x
  have hM_le (j : ℤ) (x : RealVector 1 × RealVector 1) :
      M j x ≤ ∑' N, G N j x := by
    have hest := w.estimate j (x.1 0, x.2 0)
    have heq : (∑' N, G N j x) =
        C_increaseDataGaussianExpansion * Real.rpow 2 (-((h : ℝ) / 3)) *
          ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
            ∑ b ∈ w.bracket.B,
              twoDimensionalGaussian
                (fun r => gaussianExpansionPair (w.bracket.scales b) m r j)
                (w.bracket.orientation b) (x.1 0, x.2 0) := by
      rw [← aux_reductionFinTwoNatEnum.tsum_eq]
      rw [← tsum_mul_left]
      apply tsum_congr
      intro N
      unfold G aux_reductionGaussianTerm aux_reductionGaussianSum
      ring
    change |reductionNKernel n D h j (x.1 0, x.2 0)| ≤ ∑' N, G N j x
    rw [heq]
    simpa only [neg_div] using hest
  have hphi (j : ℤ) : MemW0 (phi j) := by
    simpa [phi, reductionSigma] using squareRootGaussianDifference_memW0
      (smul_mem_A D.a_spaced (by positivity)) j
  have hpartial (N : ℕ) :
      kernelSequenceSeminorm n 2 (by omega) hn
        (fun j => tensorSquareExtension 2 (by omega) (Fin.last 1)
          (fun x => ∑ r ∈ Finset.range N, G r j x) (phi j)) ≤ A := by
    simpa [G, phi, A, neg_div] using aux_reduction_partial_bound hn D h w N
  have hmain := aux_kernelSequenceSeminorm_tensorSquareExtension_le_of_base_majorant
    (n := n) (k := 1) (by omega) hn M G phi A hM hM_nonneg hG hG_nonneg hG_sum
      hM_le hphi hpartial
  have heq : (fun j => reductionMajorantKernel n D h j) =
      fun j => tensorSquareExtension 2 (by omega) (Fin.last 1) (M j) (phi j) := by
    funext j y
    unfold M phi reductionMajorantKernel tensorSquareExtension tensorSquare
    rw [aux_reductionBase_apply]
    simp [aux_eraseVector]
    ring
  rw [heq]
  simpa [A] using hmain
end Auto

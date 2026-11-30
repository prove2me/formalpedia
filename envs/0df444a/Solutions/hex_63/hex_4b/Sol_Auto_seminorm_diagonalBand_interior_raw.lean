-- Prove2me | solution 1 for Auto.seminorm_diagonalBand_interior_raw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:56:54.850885+00:00
-- url     : https://prove2.me/submissions/b63e49f2-f318-406b-8a3a-bb02fea25536

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_a4.hex_57.Thm_Auto_CnReduction_nonneg
public import Theorems.hex_a9.hex_84.Thm_Auto_CincreaseDataReduction_nonneg
public import Theorems.hex_f8.hex_45.Thm_Auto_lift_reductionN_memW0
public import Theorems.hex_9b.hex_be.Thm_Auto_sum_eLpNorm_lift_reductionN_toReal_le
public import Theorems.hex_86.hex_f8.Thm_Auto_cauchySchwarzLift_reduction_eq
public import Theorems.hex_05.hex_43.Thm_Auto_cauchySchwarzKernel_diagonalBand_eq
public import Theorems.hex_05.hex_10.Thm_Auto_aux_kernelSequenceSeminorm_one_le_of_cauchySchwarz
public import Theorems.hex_d9.hex_ef.Thm_Auto_cauchySchwarzAtK_bound
public import Theorems.hex_81.hex_04.Thm_Auto_increaseDataReduction
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A
public import Theorems.hex_35.hex_a2.Thm_Auto_squareRootGaussianDifference_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 < n)
    (D : ReductionData) (h : ℕ) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_diagonalBandSequence D h) ≤
      ENNReal.ofReal (Real.sqrt C_nReduction *
        Real.sqrt (C_increaseDataReduction * Real.rpow 2 (-(h : ℝ) / 4))) := by
  let T : KernelSequence 2 := fun j => reductionMajorantKernel n D h j
  refine aux_kernelSequenceSeminorm_one_le_of_cauchySchwarz (n := n) hn
    (aux_diagonalBandSequence D h) T
    (C := C_nReduction)
    (U := C_increaseDataReduction * Real.rpow 2 (-(h : ℝ) / 4))
    CnReduction_nonneg ?_ ?_ ?_
  · exact mul_nonneg CincreaseDataReduction_nonneg (Real.rpow_nonneg (by norm_num) _)
  · simpa [T] using increaseDataReduction (show 2 ≤ n by omega) D h
  · intro J F
    let rho : Fin J.1 → MKernel 1 := fun l =>
      aux_liftPlaneKernel (reductionNKernel n D h (l.1 : ℤ))
    let phi : Fin J.1 → ℝ → ℝ := fun l => reductionSigma D h (l.1 : ℤ)
    have hrho (l : Fin J.1) : MemW0 (rho l) := by
      dsimp [rho]
      exact lift_reductionN_memW0 (show 2 ≤ n by omega) D h (l.1 : ℤ)
    have hphi (l : Fin J.1) : MemW0 (phi l) := by
      dsimp [phi, reductionSigma]
      exact squareRootGaussianDifference_memW0
        (smul_mem_A D.a_spaced (by positivity)) (l.1 : ℤ)
    have hkernel :
        (fun y => ∑ j ∈ Finset.range J.1, aux_diagonalBandSequence D h (j : ℤ) y) =
          cauchySchwarzKernel rho phi (0 : Fin 1) := by
      simpa [rho, phi] using cauchySchwarzKernel_diagonalBand_eq hn D h J.1
    have hlift :
        (fun y => ∑ j ∈ Finset.range J.1, T (j : ℤ) y) =
          cauchySchwarzLift rho phi := by
      simpa [T, rho, phi] using cauchySchwarzLift_reduction_eq (n := n) D h J.1
    have hmass : (∑ l : Fin J.1, (eLpNorm (rho l) 1 volume).toReal) ≤
        C_nReduction * (J.1 : ℝ) := by
      simpa [rho] using sum_eLpNorm_lift_reductionN_toReal_le
        (show 2 ≤ n by omega) D h J.1
    have hCS := cauchySchwarzAtK_bound n 1 J.1 (by omega) (by omega) (by omega)
      rho phi hrho hphi (0 : Fin 1) F.1 F.2
    calc
      |prismForm n 1 (by omega) (by omega)
          (fun y => ∑ j ∈ Finset.range J.1, aux_diagonalBandSequence D h (j : ℤ) y)
          (fun r => F.1 r)| =
          |prismForm n 1 (by omega) (by omega)
            (cauchySchwarzKernel rho phi (0 : Fin 1)) (fun r => F.1 r)| := by
            rw [hkernel]
      _ ≤ Real.sqrt |prismForm n 2 (by omega) (by omega)
          (cauchySchwarzLift rho phi) (fun r => F.1 r)| *
          Real.sqrt (∑ l : Fin J.1, (eLpNorm (rho l) 1 volume).toReal) := hCS
      _ ≤ Real.sqrt |prismForm n 2 (by omega) (by omega)
          (cauchySchwarzLift rho phi) (fun r => F.1 r)| *
          Real.sqrt (C_nReduction * (J.1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmass) (Real.sqrt_nonneg _)
      _ = Real.sqrt |prismForm n 2 (by omega) (by omega)
          (fun y => ∑ j ∈ Finset.range J.1, T (j : ℤ) y)
          (fun r => F.1 r)| * Real.sqrt (C_nReduction * (J.1 : ℝ)) := by
        rw [← hlift]
end Auto

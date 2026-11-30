-- Prove2me | solution 1 for Auto.aux_kernelSequenceSeminorm_odd_subsequence_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:14:44.927132+00:00
-- url     : https://prove2.me/submissions/ca388a9d-9cf2-43c0-bdea-3fc72e6e8ba1

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_fc.hex_85.Thm_Auto_aux_odd_sum_le_double_sum
public import Theorems.hex_0c.hex_dc.Thm_Auto_aux_nonWhitneySkip_weight
public import Theorems.hex_4c.hex_09.Thm_Auto_aux_prismForm_finset_sum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (M : KernelSequence 1) (hM : MemKernelSequence 1 M)
    (hpos : ∀ (j : ℤ) (F : NormalizedFunctionTuple n),
      0 ≤ prismForm n 1 (by omega) (by omega) (M j) (fun q => F.1 q))
    (C : ℝ)
    (hbound : kernelSequenceSeminorm n 1 (by omega) (by omega) M ≤ ENNReal.ofReal C) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (fun j => M (2 * j + 1)) ≤
      ENNReal.ofReal
        (Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) * C) := by
  classical
  unfold kernelSequenceSeminorm
  refine iSup_le fun J => ?_
  refine iSup_le fun F => ?_
  let p : ℕ → ℝ := fun j =>
    prismForm n 1 (by omega) (by omega) (M (j : ℤ)) (fun q => F.1 q)
  have hp_nonneg (j : ℕ) : 0 ≤ p j := by
    dsimp [p]
    exact hpos (j : ℤ) F
  have hlin (N : ℕ) :
      prismForm n 1 (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range N, M (j : ℤ) y) (fun q => F.1 q) =
        ∑ j ∈ Finset.range N, p j := by
    simpa [p] using
      (aux_prismForm_finset_sum (n := n) (k := 1) (by omega) (by omega)
        (Finset.range N) (fun j : ℕ => M (j : ℤ))
        (by
          intro j hj
          exact hM (j : ℤ)) F.1)
  have hskiplin :
      prismForm n 1 (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range J.1, M (2 * (j : ℤ) + 1) y)
        (fun q => F.1 q) =
        ∑ j ∈ Finset.range J.1, p (2 * j + 1) := by
    simpa [p] using
      (aux_prismForm_finset_sum (n := n) (k := 1) (by omega) (by omega)
        (Finset.range J.1) (fun j : ℕ => M (2 * (j : ℤ) + 1))
        (by
          intro j hj
          exact hM (2 * (j : ℤ) + 1)) F.1)
  have hskip_nonneg : 0 ≤ ∑ j ∈ Finset.range J.1, p (2 * j + 1) := by
    apply Finset.sum_nonneg
    intro j hj
    exact hp_nonneg _
  have hsumle : (∑ j ∈ Finset.range J.1, p (2 * j + 1)) ≤
      ∑ r ∈ Finset.range (2 * J.1), p r :=
    aux_odd_sum_le_double_sum p hp_nonneg J.1
  have hfull_nonneg : 0 ≤ ∑ r ∈ Finset.range (2 * J.1), p r := by
    apply Finset.sum_nonneg
    intro r hr
    exact hp_nonneg r
  have hfullENN : ENNReal.ofReal
      (min 1 (Real.rpow ((2 * J.1 : ℕ) : ℝ)
        (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
        |prismForm n 1 (by omega) (by omega)
          (fun y => ∑ j ∈ Finset.range (2 * J.1), M (j : ℤ) y)
          (fun q => F.1 q)|) ≤ ENNReal.ofReal C := by
    calc
      ENNReal.ofReal
          (min 1 (Real.rpow ((2 * J.1 : ℕ) : ℝ)
            (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
            |prismForm n 1 (by omega) (by omega)
              (fun y => ∑ j ∈ Finset.range (2 * J.1), M (j : ℤ) y)
              (fun q => F.1 q)|) ≤
          kernelSequenceSeminorm n 1 (by omega) (by omega) M := by
            unfold kernelSequenceSeminorm
            let J2 : {K : ℕ // 0 < K} := ⟨2 * J.1, by omega⟩
            apply le_iSup_of_le J2
            apply le_iSup_of_le F
            simp [J2]
      _ ≤ ENNReal.ofReal C := hbound
  have hweight := aux_nonWhitneySkip_weight hn J.2
  rw [hskiplin, abs_of_nonneg hskip_nonneg]
  have hreal :
      min 1 (Real.rpow (J.1 : ℝ)
        (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
        (∑ j ∈ Finset.range J.1, p (2 * j + 1)) ≤
      Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) *
        (min 1 (Real.rpow ((2 * J.1 : ℕ) : ℝ)
          (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
          (∑ r ∈ Finset.range (2 * J.1), p r)) := by
    calc
      min 1 (Real.rpow (J.1 : ℝ)
        (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
          (∑ j ∈ Finset.range J.1, p (2 * j + 1)) ≤
        min 1 (Real.rpow (J.1 : ℝ)
          (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
          (∑ r ∈ Finset.range (2 * J.1), p r) := by
            exact mul_le_mul_of_nonneg_left hsumle
              (le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ = Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) *
          (min 1 (Real.rpow ((2 * J.1 : ℕ) : ℝ)
            (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
            (∑ r ∈ Finset.range (2 * J.1), p r)) := by
              rw [hweight]
              ring
  have hfactor_nonneg : 0 ≤ Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) :=
    Real.rpow_nonneg (by norm_num) _
  calc
    ENNReal.ofReal
        (min 1 (Real.rpow (J.1 : ℝ)
          (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
          (∑ j ∈ Finset.range J.1, p (2 * j + 1))) ≤
        ENNReal.ofReal
          (Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) *
            (min 1 (Real.rpow ((2 * J.1 : ℕ) : ℝ)
              (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
              (∑ r ∈ Finset.range (2 * J.1), p r))) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ)))) *
        ENNReal.ofReal
          (min 1 (Real.rpow ((2 * J.1 : ℕ) : ℝ)
            (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
            (∑ r ∈ Finset.range (2 * J.1), p r)) :=
      ENNReal.ofReal_mul hfactor_nonneg
    _ = ENNReal.ofReal (Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ)))) *
        ENNReal.ofReal
          (min 1 (Real.rpow ((2 * J.1 : ℕ) : ℝ)
            (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
            |prismForm n 1 (by omega) (by omega)
              (fun y => ∑ j ∈ Finset.range (2 * J.1), M (j : ℤ) y)
              (fun q => F.1 q)|) := by
        rw [hlin (2 * J.1), abs_of_nonneg hfull_nonneg]
    _ ≤ ENNReal.ofReal (Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ)))) *
        ENNReal.ofReal C := by gcongr
    _ = ENNReal.ofReal
        (Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) * C) :=
      (ENNReal.ofReal_mul hfactor_nonneg).symm
end Auto

-- Prove2me | solution 1 for Auto.aux_kernelSequenceSeminorm_residue_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:22:37.414716+00:00
-- url     : https://prove2.me/submissions/72c5b604-859d-459a-acbc-22d7cfcba807

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_56.hex_79.Thm_Auto_aux_whitney_normalizer_antitone
public import Theorems.hex_22.hex_69.Thm_Auto_aux_whitney_residue_kernel_sum
public import Theorems.hex_0d.hex_8f.Thm_Auto_aux_whitney_prismForm_zero
public import Theorems.hex_83.hex_41.Thm_Auto_aux_whitney_ennreal_sum_eleven_ofReal
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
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
    (M : KernelSequence 1) (hM : MemKernelSequence 1 M) (C : ℝ)
    (hbound : ∀ s : Fin 11,
      kernelSequenceSeminorm n 1 (by omega) (by omega)
        (fun j => M (11 * j + (s.1 : ℤ))) ≤ ENNReal.ofReal C) :
    kernelSequenceSeminorm n 1 (by omega) (by omega) M ≤
      ENNReal.ofReal (11 * C) := by
  classical
  unfold kernelSequenceSeminorm
  refine iSup_le fun J => ?_
  refine iSup_le fun F => ?_
  let K : Fin 11 → ℕ := fun s => (J.1 + 10 - s.1) / 11
  let N : Fin 11 → KernelSequence 1 :=
    fun s j => M (11 * j + (s.1 : ℤ))
  let p : Fin 11 → ℝ := fun s =>
    prismForm n 1 (by omega) (by omega)
      (fun y => ∑ q ∈ Finset.range (K s), N s (q : ℤ) y)
      (fun q => F.1 q)
  have hNmem (s : Fin 11) : MemKernelSequence 1 (N s) := by
    intro j
    dsimp [N]
    exact hM _
  have hK_le (s : Fin 11) : K s ≤ J.1 := by
    dsimp [K]
    omega
  have hlin :
      prismForm n 1 (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range J.1, M (j : ℤ) y)
        (fun q => F.1 q) = ∑ s, p s := by
    rw [aux_whitney_residue_kernel_sum M J.1]
    simpa [p, N, K] using
      (aux_prismForm_finset_sum (n := n) (k := 1) (by omega) (by omega)
        (Finset.univ : Finset (Fin 11))
        (fun s => fun y => ∑ q ∈ Finset.range (K s), N s (q : ℤ) y)
        (by
          intro s hs
          apply aux_memW0_finset_sum
          intro q hq
          exact hNmem s (q : ℤ)) F.1)
  let w : ℝ := min 1 (Real.rpow (J.1 : ℝ)
    (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1)))
  let wK : Fin 11 → ℝ := fun s => min 1 (Real.rpow (K s : ℝ)
    (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1)))
  have hw : 0 ≤ w := by
    dsimp [w]
    exact le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hp_zero (s : Fin 11) (hKs : K s = 0) : p s = 0 := by
    dsimp [p]
    rw [hKs]
    simp only [Finset.sum_range_zero]
    exact aux_whitney_prismForm_zero (by omega) F
  have hweight (s : Fin 11) : w * |p s| ≤ wK s * |p s| := by
    by_cases hKs : K s = 0
    · rw [hp_zero s hKs]
      simp
    · exact mul_le_mul_of_nonneg_right
        (aux_whitney_normalizer_antitone hn (Nat.pos_of_ne_zero hKs) (hK_le s))
        (abs_nonneg _)
  have hreal : w * |∑ s, p s| ≤ ∑ s, wK s * |p s| := by
    calc
      w * |∑ s, p s| ≤ w * ∑ s, |p s| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw
      _ = ∑ s, w * |p s| := Finset.mul_sum _ _ _
      _ ≤ ∑ s, wK s * |p s| := by
        apply Finset.sum_le_sum
        intro s hs
        exact hweight s
  have hclassbound (s : Fin 11) (hKs : 0 < K s) :
      ENNReal.ofReal (wK s * |p s|) ≤ ENNReal.ofReal C := by
    calc
      ENNReal.ofReal (wK s * |p s|) ≤
          kernelSequenceSeminorm n 1 (by omega) (by omega) (N s) := by
        unfold kernelSequenceSeminorm
        let Ks : {q : ℕ // 0 < q} := ⟨K s, hKs⟩
        apply le_iSup_of_le Ks
        apply le_iSup_of_le F
        simp [Ks, wK, p]
      _ ≤ ENNReal.ofReal C := by
        simpa [N] using hbound s
  have hsumclass :
      (∑ s, ENNReal.ofReal (wK s * |p s|)) ≤ ∑ _ : Fin 11, ENNReal.ofReal C := by
    apply Finset.sum_le_sum
    intro s hs
    by_cases hKs : K s = 0
    · rw [hp_zero s hKs]
      simp
    · exact hclassbound s (Nat.pos_of_ne_zero hKs)
  rw [hlin]
  change ENNReal.ofReal (w * |∑ s, p s|) ≤ ENNReal.ofReal (11 * C)
  calc
    ENNReal.ofReal (w * |∑ s, p s|) ≤
        ENNReal.ofReal (∑ s, wK s * |p s|) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ∑ s, ENNReal.ofReal (wK s * |p s|) := by
      apply ENNReal.ofReal_sum_of_nonneg
      intro s hs
      exact mul_nonneg
        (le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (abs_nonneg _)
    _ ≤ ∑ _ : Fin 11, ENNReal.ofReal C := hsumclass
    _ = ENNReal.ofReal (11 * C) := aux_whitney_ennreal_sum_eleven_ofReal C
end Auto

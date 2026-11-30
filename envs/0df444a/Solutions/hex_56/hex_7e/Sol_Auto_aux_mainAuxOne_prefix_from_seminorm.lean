-- Prove2me | solution 1 for Auto.aux_mainAuxOne_prefix_from_seminorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:22:20.314775+00:00
-- url     : https://prove2.me/submissions/9e5c82d7-ed57-4b14-8e43-57c4a093da60

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_b7.hex_37.Thm_Auto_aux_mainAuxOne_normalizer_mul_variation

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (M : KernelSequence 1) (C : ℝ)
    (hM : kernelSequenceSeminorm n 1 (by omega) (by omega) M ≤ ENNReal.ofReal C)
    (J : ℕ) (hJ : 0 < J) (F : NormalizedFunctionTuple n) :
    ENNReal.ofReal
      |prismForm n 1 (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y)
        (fun i => F.1 i)| ≤
      ENNReal.ofReal C * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  let w : ℝ := min 1
    (Real.rpow (J : ℝ) (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1)))
  have hterm : ENNReal.ofReal
      (w * |prismForm n 1 (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y)
        (fun i => F.1 i)|) ≤
      kernelSequenceSeminorm n 1 (by omega) (by omega) M := by
    unfold kernelSequenceSeminorm
    apply le_iSup_of_le ⟨J, hJ⟩
    apply le_iSup_of_le F
    rfl
  have hterm' : ENNReal.ofReal
      (w * |prismForm n 1 (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y)
        (fun i => F.1 i)|) ≤ ENNReal.ofReal C := hterm.trans hM
  have hwr : ENNReal.ofReal w * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) = 1 := by
    dsimp [w]
    exact aux_mainAuxOne_normalizer_mul_variation n hn J hJ
  rw [ENNReal.ofReal_mul (by
    dsimp [w]
    exact le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _))] at hterm'
  calc
    ENNReal.ofReal
        |prismForm n 1 (by omega) (by omega)
          (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y)
          (fun i => F.1 i)| =
        1 * ENNReal.ofReal
          |prismForm n 1 (by omega) (by omega)
            (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y)
            (fun i => F.1 i)| := by rw [one_mul]
    _ = (ENNReal.ofReal w * ENNReal.ofReal ((J : ℝ) ^ variationExponent n)) *
        ENNReal.ofReal
          |prismForm n 1 (by omega) (by omega)
            (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y)
            (fun i => F.1 i)| := by rw [hwr]
    _ = (ENNReal.ofReal w * ENNReal.ofReal
        |prismForm n 1 (by omega) (by omega)
          (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y)
          (fun i => F.1 i)|) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by ac_rfl
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) :=
      mul_le_mul_of_nonneg_right hterm' bot_le
end Auto

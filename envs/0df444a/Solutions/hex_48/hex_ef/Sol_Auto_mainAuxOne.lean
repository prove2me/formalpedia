-- Prove2me | solution 1 for Auto.mainAuxOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:09:50.314221+00:00
-- url     : https://prove2.me/submissions/1f41a8dc-1a82-4ba0-b2af-fb0e3060bbd6

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_5a.hex_23.Thm_Auto_aux_mainAuxOne_extend_dyadic_chain
public import Theorems.hex_56.hex_7e.Thm_Auto_aux_mainAuxOne_prefix_from_seminorm
public import Theorems.hex_b5.hex_18.Thm_Auto_aux_mainAuxOne_twistedAverage_window
public import Theorems.hex_d6.hex_4f.Thm_Auto_aux_mainAuxOne_rescaled_sequence_bound
public import Theorems.hex_23.hex_26.Thm_Auto_aToLambda_fin_sum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (psi : SchwartzMap ℝ ℝ)
    (hpsi : aux_mainAuxiliaryHypotheses psi)
    (f : ReductionNormalizedTuple n) (t : ℝ) (ht : t ∈ Set.Icc 1 2)
    (J : ℕ) (hJ : 0 < J) (k : aux_dyadicChain J) :
    ∑ j : Fin J,
      eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc) * t) (fun x ↦ psi x)
        (fun i x ↦ f.1 i x)) 2 volume ^ 2 ≤
      ENNReal.ofReal (C_mainAuxOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  classical
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  obtain ⟨a, ha, ha_restrict⟩ := aux_mainAuxOne_extend_dyadic_chain J hJ k
  let phi : Fin J → SchwartzMap ℝ ℝ := fun j =>
    aux_mainAuxOne_windowSchwartz psi (a (j : ℤ) * t) (mul_pos (ha (j : ℤ)).1 htpos)
  obtain ⟨F, hFnorm, hsum⟩ := aToLambda_fin_sum (n := n) (J := J) (by omega) phi f.1
  let Fnorm : NormalizedFunctionTuple n := ⟨F, by
    intro i
    convert (hFnorm i ((2 : ℝ≥0∞) ^ (i.val + min (n - i.val) 2))).trans
      (f.2 i) using 1; norm_num⟩
  let M : KernelSequence 1 := fun j y => aux_liftPlaneKernel
    (tensorSquare (aux_mainAuxOne_windowSchwartz psi (a j * t)
      (mul_pos (ha j).1 htpos))) y
  have hMbound : kernelSequenceSeminorm n 1 (by omega) (by omega) M ≤
      ENNReal.ofReal (C_mainAuxOne n) := by
    dsimp [M]
    exact aux_mainAuxOne_rescaled_sequence_bound hn psi hpsi t ht a ha
  have hprefix := aux_mainAuxOne_prefix_from_seminorm hn M (C_mainAuxOne n) hMbound J hJ Fnorm
  have hleft :
      (∑ j : Fin J,
        eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc) * t)
          (fun x ↦ psi x) (fun i x ↦ f.1 i x)) 2 volume ^ 2) =
      ∑ j : Fin J,
        eLpNorm (twistedAverage (phi j) (fun i x ↦ f.1 i x)) 2 volume ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [phi]
    rw [aux_mainAuxOne_twistedAverage_window]
    rw [ha_restrict j]
  have hkernel :
      (fun y : RealVector 1 × RealVector 1 =>
        ∑ j : Fin J, phi j (y.1 0) * phi j (y.2 0)) =
      fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y := by
    funext y
    let g : ℕ → ℝ := fun r => if hr : r < J then M (r : ℤ) y else 0
    calc
      (∑ j : Fin J, phi j (y.1 0) * phi j (y.2 0)) =
          ∑ r ∈ Finset.range J, g r := by
            rw [← Fin.sum_univ_eq_sum_range g J]
            apply Finset.sum_congr rfl
            intro j hj
            dsimp [g]
            rw [if_pos j.2]
            simp only [M, phi, aux_liftPlaneKernel, tensorSquare]
      _ = ∑ r ∈ Finset.range J, M (r : ℤ) y := by
            apply Finset.sum_congr rfl
            intro r hr
            dsimp [g]
            rw [if_pos (Finset.mem_range.mp hr)]
  have hsum' :
      (∑ j : Fin J,
        eLpNorm (twistedAverage (phi j) (fun i x ↦ f.1 i x)) 2 volume ^ 2) =
      ENNReal.ofReal
        (prismForm n 1 (by omega) (by omega)
          (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y)
          (fun i x ↦ F i x)) := by
    rw [hsum, hkernel]
  calc
    ∑ j : Fin J,
        eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc) * t)
          (fun x ↦ psi x) (fun i x ↦ f.1 i x)) 2 volume ^ 2 =
        ENNReal.ofReal
          (prismForm n 1 (by omega) (by omega)
            (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y)
            (fun i x ↦ F i x)) := hleft.trans hsum'
    _ ≤ ENNReal.ofReal
        |prismForm n 1 (by omega) (by omega)
          (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y)
          (fun i x ↦ F i x)| :=
      ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ENNReal.ofReal (C_mainAuxOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
      simpa [Fnorm] using hprefix
end Auto

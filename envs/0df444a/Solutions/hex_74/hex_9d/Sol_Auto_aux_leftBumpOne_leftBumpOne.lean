-- Prove2me | solution 1 for Auto.aux_leftBumpOne_leftBumpOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:09:46.950537+00:00
-- url     : https://prove2.me/submissions/0b6fc271-dfc2-492b-ae0b-4c40c2dd1162

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_da.hex_1b.Thm_Auto_leftBumpOneLong
public import Theorems.hex_7f.hex_ee.Thm_Auto_aux_leftBumpOne_long_nonneg
public import Theorems.hex_cf.hex_57.Thm_Auto_aux_leftBumpOne_leftBumpOne_local_finset_bound
public import Theorems.hex_38.hex_b3.Thm_Auto_aux_leftBumpOne_shortLong_finish_of_local
public import Theorems.hex_4a.hex_fd.Thm_Auto_aux_leftBumpOne_variationBound_of_oneRescaled
public import Theorems.hex_77.hex_3a.Thm_Auto_aux_leftBumpOne_variationBound_neg
public import Theorems.hex_4a.hex_07.Thm_Auto_aux_leftBumpOne_phiTwo_eq_neg_oneRescaled_phiFour
public import Theorems.hex_88.hex_f1.Thm_Auto_phiFourSchwartz_apply


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n) (k : ℤ)
    (hk : k ≤ -1) :
    aux_variationBound (C_leftBumpOne n * Real.rpow 2 ((k : ℝ) / 2))
      (windowBasedBumpFunctions.phiTwo b k) f.1 := by
  let phi : SchwartzMap ℝ ℝ := phiFourSchwartz b k
  let B : ℝ := 16 * Real.sqrt (C_leftBumpOneShortOne n) *
    Real.sqrt (C_leftBumpOneShortTwo n) * Real.rpow 2 ((k : ℝ) / 2)
  let A : ℝ := C_leftBumpOneLong n * Real.rpow 2 ((k : ℝ) / 2)
  have hphi : (fun x : ℝ ↦ phi x) = windowBasedBumpFunctions.phiFour b k := by
    funext x
    exact phiFourSchwartz_apply b k x
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (by norm_num) _)
  have hAnonneg : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (aux_leftBumpOne_long_nonneg n) (Real.rpow_nonneg (by norm_num) _)
  have hlong : aux_dyadicVariationBound A (fun x ↦ phi x) f.1 := by
    simpa [A, hphi] using leftBumpOneLong hn b f k hk
  have hlocal : ∀ (J : ℕ), 0 < J → ∀ κ : Finset ℤ, κ.card ≤ J + 1 →
      ∑ ell ∈ κ,
        (finiteVariationSeminorm
          (fun s : aux_dyadicInterval ell ↦
            aux_leftBumpOne_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
        ENNReal.ofReal B * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
    intro J hJ κ hcard
    let Q : ℝ := Real.sqrt (C_leftBumpOneShortOne n) *
      Real.sqrt (C_leftBumpOneShortTwo n) * Real.rpow 2 ((k : ℝ) / 2)
    have hlocal0 := aux_leftBumpOne_leftBumpOne_local_finset_bound hn b f k hk J hJ κ hcard
    calc
      ∑ ell ∈ κ,
        (finiteVariationSeminorm
          (fun s : aux_dyadicInterval ell ↦
            aux_leftBumpOne_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
          16 * ENNReal.ofReal Q * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
            simpa [phi, Q] using hlocal0
      _ = ENNReal.ofReal B * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
            have hBsplit : B = 16 * Q := by
              dsimp [B, Q]
              ring
            rw [hBsplit, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
            norm_num
  have hshort := aux_leftBumpOne_shortLong_finish_of_local hn phi f B A
    hBnonneg hAnonneg hlong hlocal
  have hcoef : 8 * B + 2 * A =
      C_leftBumpOne n * Real.rpow 2 ((k : ℝ) / 2) := by
    dsimp [B, A, C_leftBumpOne]
    ring
  rw [hcoef] at hshort
  let a : ℝ := (2 : ℝ) ^ k
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hcomp : aux_oneRescaled a⁻¹ (aux_oneRescaled a (fun x ↦ phi x)) =
      fun x ↦ phi x := by
    funext x
    unfold aux_oneRescaled
    field_simp [ha.ne']
  rw [← hcomp] at hshort
  have hrescaled := aux_leftBumpOne_variationBound_of_oneRescaled a⁻¹ (inv_pos.mpr ha)
    (C_leftBumpOne n * Real.rpow 2 ((k : ℝ) / 2))
    (aux_oneRescaled a (fun x ↦ phi x)) f.1 hshort
  have hneg := aux_leftBumpOne_variationBound_neg
    (C_leftBumpOne n * Real.rpow 2 ((k : ℝ) / 2))
    (aux_oneRescaled a (fun x ↦ phi x)) f.1 hrescaled
  have hphiTwo : windowBasedBumpFunctions.phiTwo b k =
      -aux_oneRescaled a (fun x ↦ phi x) := by
    calc
      windowBasedBumpFunctions.phiTwo b k =
          -aux_oneRescaled ((2 : ℝ) ^ k) (windowBasedBumpFunctions.phiFour b k) :=
            aux_leftBumpOne_phiTwo_eq_neg_oneRescaled_phiFour b k
      _ = -aux_oneRescaled a (fun x ↦ phi x) := by
            rw [← hphi]
  rw [hphiTwo]
  exact hneg
end Auto

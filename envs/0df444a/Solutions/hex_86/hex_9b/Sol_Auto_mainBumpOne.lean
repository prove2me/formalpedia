-- Prove2me | solution 1 for Auto.mainBumpOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:14:37.751858+00:00
-- url     : https://prove2.me/submissions/d7b63abb-7b50-4e32-adec-67956c673f01

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_94.hex_b7.Thm_Auto_shortLongFtcReduction
public import Theorems.hex_f5.hex_23.Thm_Auto_mainBumpOneLong
public import Theorems.hex_c9.hex_8c.Thm_Auto_aux_mainBumpOne_psi_T_hypotheses
public import Theorems.hex_87.hex_a4.Thm_Auto_aux_mainBumpOne_variationBound_const_mul
public import Theorems.hex_a8.hex_3f.Thm_Auto_aux_mainBumpOne_dyadicVariationBound_const_mul
public import Theorems.hex_6e.hex_00.Thm_Auto_aux_mainBumpOne_C_long_pos

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (f : ReductionNormalizedTuple n) :
    aux_variationBound (C_mainBumpOne n) (fun x ↦ phi0 x) f.1 := by
  let c : ℝ := 3 * C_uniPair
  let psi : SchwartzMap ℝ ℝ := c⁻¹ • phi0
  have hc : 0 < c := by
    dsimp [c]
    norm_num [C_uniPair]
  have hpsi_eq : psi = aux_mainBumpOne_psi phi0 := by
    rfl
  have hTpsi : aux_mainAuxiliaryFourierHypotheses
      (Auto.aux_sd_T (fun x ↦ psi x)) := by
    rw [hpsi_eq]
    exact aux_mainBumpOne_psi_T_hypotheses phi0 hpair.1
  have hTpsiBump : aux_mainAuxiliaryFourierHypotheses
      (Auto.aux_T (fun x ↦ psi x)) := by
    have hreal : Auto.aux_T (fun x ↦ psi x) =
        Auto.aux_sd_T (fun x ↦ psi x) := by
      funext x
      unfold Auto.aux_T
        Auto.aux_sd_T
      rfl
    rw [hreal]
    exact hTpsi
  have hlong : aux_dyadicVariationBound (C_mainBumpOneLong n)
      (fun x ↦ phi0 x) f.1 :=
    mainBumpOneLong hn phi0 phi1 hpair f
  have hdyadic : aux_dyadicVariationBound
      ((c⁻¹) ^ 2 * C_mainBumpOneLong n) (fun x ↦ psi x) f.1 := by
    have h := aux_mainBumpOne_dyadicVariationBound_const_mul c⁻¹
      (inv_nonneg.mpr hc.le) (C_mainBumpOneLong n) (fun x ↦ phi0 x) f.1 hlong
    simpa [psi, smul_apply] using h
  have hApos : 0 < (c⁻¹) ^ 2 * C_mainBumpOneLong n := by
    exact mul_pos (sq_pos_of_pos (inv_pos.mpr hc)) (aux_mainBumpOne_C_long_pos n)
  have hshort : aux_variationBound
      (16 * C_mainAuxOne n + 2 * ((c⁻¹) ^ 2 * C_mainBumpOneLong n))
      (fun x ↦ psi x) f.1 :=
    shortLongFtcReduction hn psi hTpsiBump f 1 (by norm_num)
      ((c⁻¹) ^ 2 * C_mainBumpOneLong n) hApos hdyadic
  have hrescaled := aux_mainBumpOne_variationBound_const_mul c hc.le
    (16 * C_mainAuxOne n + 2 * ((c⁻¹) ^ 2 * C_mainBumpOneLong n))
    (fun x ↦ psi x) f.1 hshort
  have hC : c ^ 2 *
      (16 * C_mainAuxOne n + 2 * ((c⁻¹) ^ 2 * C_mainBumpOneLong n)) =
      C_mainBumpOne n := by
    calc
      c ^ 2 * (16 * C_mainAuxOne n +
          2 * ((c⁻¹) ^ 2 * C_mainBumpOneLong n)) =
          16 * c ^ 2 * C_mainAuxOne n + 2 * C_mainBumpOneLong n := by
            field_simp [hc.ne']
      _ = C_mainBumpOne n := by
            dsimp [c]
            simp only [C_mainBumpOne]
            ring
  have hfun : (fun x ↦ c * psi x) = fun x ↦ phi0 x := by
    funext x
    dsimp [psi]
    change c * (c⁻¹ * phi0 x) = phi0 x
    field_simp [hc.ne']
  rw [hC, hfun] at hrescaled
  exact hrescaled
end Auto

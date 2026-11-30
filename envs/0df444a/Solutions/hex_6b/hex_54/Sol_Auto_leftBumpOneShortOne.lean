-- Prove2me | solution 1 for Auto.leftBumpOneShortOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:07:00.223719+00:00
-- url     : https://prove2.me/submissions/e84a6817-3229-4e86-bf30-f062dba9e670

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
public import Theorems.hex_c3.hex_75.Thm_Auto_aux_leftBumpOneShort_continuous_aToLambda_integralFct
public import Theorems.hex_d8.hex_63.Thm_Auto_aux_leftBumpOneShort_normalized_diagonal_bound
public import Theorems.hex_2f.hex_bc.Thm_Auto_aux_leftBumpOneShort_zero_energy_sum
public import Theorems.hex_e5.hex_2b.Thm_Auto_aux_leftBumpOneShort_scaled_integralM_prefix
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
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n)
    (k : ℤ) (hk : k ≤ -1) (J : ℕ) (hJ : 0 < J)
    (ell : aux_dyadicChain J) :
    ∑ j : Fin J,
      ENNReal.ofReal (Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2)) *
        ∫⁻ t in Set.Icc (1 : ℝ) 2,
          ENNReal.ofReal t⁻¹ *
            eLpNorm
              (twistedAverageAtScale ((2 : ℝ) ^ (ell.1 j.castSucc) * t)
                (windowBasedBumpFunctions.phiFour b k) (fun i x ↦ f.1 i x))
              2 volume ^ 2 ≤
      ENNReal.ofReal (C_leftBumpOneShortOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  classical
  cases n with
  | zero => omega
  | succ d =>
    have hd : 1 ≤ d := by omega
    obtain ⟨a, ha, ha_restrict⟩ := aux_mainAuxOne_extend_dyadic_chain J hJ ell
    let E : Fin J → ℝ≥0∞ := fun j =>
      ∫⁻ t in Set.Icc (1 : ℝ) 2,
        ENNReal.ofReal t⁻¹ *
          eLpNorm
            (twistedAverageAtScale ((2 : ℝ) ^ (ell.1 j.castSucc) * t)
              (windowBasedBumpFunctions.phiFour b k) (fun i x => f.1 i x))
            2 volume ^ 2
    have henergy : ∀ j : Fin J,
        E j = ENNReal.ofReal
          (prismForm (d + 1) 1 (by omega) (by omega)
            (aux_leftBumpOneShort_integralM (a (j : ℤ)) (phiFourSchwartz b k))
            (fun i x =>
              Auto.aux_aToLambda.transformedFunctions f.1 i x)) := by
      intro j
      dsimp [E]
      rw [← ha_restrict j]
      simpa only [phiFourSchwartz_apply] using
        aux_leftBumpOneShort_continuous_aToLambda_integralFct d
          (a (j : ℤ)) (ha (j : ℤ)).1 (phiFourSchwartz b k) f.1
    let D : ℝ := aux_leftBumpOneShort_whitneyNormalizer
    let P : ℝ := Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2)
    let c : ℝ := D⁻¹ * P
    have hD : 0 < D := by
      simpa only [D] using aux_leftBumpOneShort_whitneyNormalizer_pos
    have hP : 0 < P := by
      dsimp [P]
      exact Real.rpow_pos_of_pos (by norm_num) _
    have hc : 0 < c := mul_pos (inv_pos.mpr hD) hP
    have hPc : D * c = P := by
      dsimp [c]
      field_simp [hD.ne']
    change ∑ j : Fin J, ENNReal.ofReal P * E j ≤
      ENNReal.ofReal (C_leftBumpOneShortOne (d + 1)) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent (d + 1))
    by_cases hzero : (fun v : RealPlane => c *
        integralFctKernel (windowBasedBumpFunctions.phiFour b k)
          (WithLp.toLp 2 ![v.1, v.2])) = 0
    · have hsum := aux_leftBumpOneShort_zero_energy_sum c hc (phiFourSchwartz b k)
        (by simpa only [phiFourSchwartz_apply] using hzero) a f P E henergy
      rw [hsum]
      exact bot_le
    · let Psi : WhitneyKernelData := aux_leftBumpOneShort_whitneyData b k hk
        (by simpa only [c, D, P] using hzero)
        (fun m hm xi =>
          aux_leftBumpOneShort_normalized_diagonal_bound b k hk m hm xi)
      have hPsi : Psi.kernel = fun v : RealPlane => c *
          integralFctKernel (fun x => phiFourSchwartz b k x)
            (WithLp.toLp 2 ![v.1, v.2]) := by
        dsimp [Psi]
        rfl
      have hmain := aux_leftBumpOneShort_scaled_integralM_prefix hd D P c hD hc hPc
        (phiFourSchwartz b k) a ha f hJ b.phi0 b.phi1 b.universalPair Psi hPsi E henergy
      have hconst : D * C_inductPositiveTermsReductionWhitney (d + 1) =
          C_leftBumpOneShortOne (d + 1) := by
        dsimp [D, aux_leftBumpOneShort_whitneyNormalizer]
        unfold C_leftBumpOneShortOne
        ring
      calc
        ∑ j : Fin J, ENNReal.ofReal P * E j ≤
            ENNReal.ofReal (D * C_inductPositiveTermsReductionWhitney (d + 1)) *
              ENNReal.ofReal ((J : ℝ) ^ variationExponent (d + 1)) := hmain
        _ = ENNReal.ofReal (C_leftBumpOneShortOne (d + 1)) *
              ENNReal.ofReal ((J : ℝ) ^ variationExponent (d + 1)) := by
              rw [hconst]
end Auto

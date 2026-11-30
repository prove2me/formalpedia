-- Prove2me | solution 1 for Auto.aux_mean_gaussian_base_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:39:52.674168+00:00
-- url     : https://prove2.me/submissions/d27617b2-789b-41e1-8287-71538c0ddb0e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8b.hex_5b.Thm_Auto_smoothDecay2
public import Theorems.hex_a4.hex_18.Thm_Auto_aux_le_maxUpTo
public import Theorems.hex_21.hex_74.Thm_Auto_meanValueBumpEstimate
public import Theorems.hex_93.hex_74.Thm_Auto_aux_gaussianBumpEstimate_contDiff
public import Theorems.hex_70.hex_e2.Thm_Auto_aux_gaussianBumpEstimate_pointwise
public import Theorems.hex_5b.hex_e2.Thm_Auto_aux_mean_profile_sSup_le
public import Theorems.hex_2a.hex_f7.Thm_Auto_aux_mean_maxUpTo_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (hN : 2 ≤ N)
    (c beta : ℝ) (phiHat : ℝ → ℂ) (hc : 0 < c)
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (x y : ℝ) :
    ‖FourierTransformInv.fourierInv (gaussianBumpQuotient beta phiHat) (x + y) -
        FourierTransformInv.fourierInv (gaussianBumpQuotient beta phiHat) x‖ ≤
      C_meanValueBumpEstimate N *
        (c * aux_maxUpTo C_gaussianBumpEstimate N) *
        min 1 (2 * Real.pi * |y|) *
        (bracketBump (x + y) ^ N + bracketBump x ^ N) := by
  let Q : ℝ → ℂ := gaussianBumpQuotient beta phiHat
  have hQ : ContDiff ℝ N Q :=
    aux_gaussianBumpEstimate_contDiff N beta phiHat hphi
  have hQsupp : tsupport Q ⊆ Set.Icc (-1 : ℝ) 1 := by
    change tsupport (fun xi : ℝ =>
      (((Auto.gaussian (beta * xi))⁻¹ : ℝ) : ℂ) * phiHat xi) ⊆ Set.Icc (-1 : ℝ) 1
    exact tsupport_mul_subset_right.trans hsupp
  have hQcompact : HasCompactSupport Q :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hQsupp
  let P : ℝ := aux_maxUpTo (fun m : ℕ =>
    ((2 * Real.pi)⁻¹ : ℝ) ^ m *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv m Q xi‖)) N
  have hPm (m : ℕ) (hm : m ≤ N) :
      ((2 * Real.pi)⁻¹ : ℝ) ^ m *
          sSup (Set.range fun xi : ℝ => ‖iteratedDeriv m Q xi‖) ≤
        c * C_gaussianBumpEstimate m := by
    apply aux_mean_profile_sSup_le
    intro xi
    dsimp [Q]
    exact aux_gaussianBumpEstimate_pointwise m c beta phiHat hc.le hbeta0 hbeta1
      (hphi.of_le (by exact_mod_cast hm)) hsupp
      (fun k hk z => hphiBound k (hk.trans hm) z) xi
  have hP : P ≤ c * aux_maxUpTo C_gaussianBumpEstimate N := by
    dsimp [P]
    apply aux_mean_maxUpTo_le
    intro m hm
    calc
      ((2 * Real.pi)⁻¹ : ℝ) ^ m *
          sSup (Set.range fun xi : ℝ => ‖iteratedDeriv m Q xi‖) ≤
        c * C_gaussianBumpEstimate m := hPm m hm
      _ ≤ c * aux_maxUpTo C_gaussianBumpEstimate N :=
        mul_le_mul_of_nonneg_left (aux_le_maxUpTo C_gaussianBumpEstimate hm) hc.le
  have hbase := meanValueBumpEstimate N (by omega)
    (FourierTransformInv.fourierInv Q) Q
    ((smoothDecay2 N hN Q hQ hQcompact).1) rfl hQsupp hQ x y
  change ‖FourierTransformInv.fourierInv Q (x + y) -
      FourierTransformInv.fourierInv Q x‖ ≤ _
  calc
    ‖FourierTransformInv.fourierInv Q (x + y) -
        FourierTransformInv.fourierInv Q x‖ ≤
      C_meanValueBumpEstimate N * P * min 1 (2 * Real.pi * |y|) *
        (bracketBump (x + y) ^ N + bracketBump x ^ N) := by
          simpa only [P] using hbase
    _ ≤ C_meanValueBumpEstimate N *
        (c * aux_maxUpTo C_gaussianBumpEstimate N) *
        min 1 (2 * Real.pi * |y|) *
        (bracketBump (x + y) ^ N + bracketBump x ^ N) := by
      have hfactor : 0 ≤ C_meanValueBumpEstimate N *
          min 1 (2 * Real.pi * |y|) *
          (bracketBump (x + y) ^ N + bracketBump x ^ N) := by
        apply mul_nonneg
        · apply mul_nonneg
          · unfold C_meanValueBumpEstimate
            positivity
          · exact le_min (by norm_num) (by positivity)
        · simp only [bracketBump]
          positivity
      calc
        C_meanValueBumpEstimate N * P * min 1 (2 * Real.pi * |y|) *
            (bracketBump (x + y) ^ N + bracketBump x ^ N) =
          (C_meanValueBumpEstimate N * min 1 (2 * Real.pi * |y|) *
            (bracketBump (x + y) ^ N + bracketBump x ^ N)) * P := by ring
        _ ≤ (C_meanValueBumpEstimate N * min 1 (2 * Real.pi * |y|) *
            (bracketBump (x + y) ^ N + bracketBump x ^ N)) *
            (c * aux_maxUpTo C_gaussianBumpEstimate N) :=
          mul_le_mul_of_nonneg_left hP hfactor
        _ = C_meanValueBumpEstimate N *
            (c * aux_maxUpTo C_gaussianBumpEstimate N) *
            min 1 (2 * Real.pi * |y|) *
              (bracketBump (x + y) ^ N + bracketBump x ^ N) := by ring
end Auto

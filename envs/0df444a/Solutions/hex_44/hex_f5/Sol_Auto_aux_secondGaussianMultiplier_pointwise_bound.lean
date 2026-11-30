-- Prove2me | solution 1 for Auto.aux_secondGaussianMultiplier_pointwise_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:22:46.263284+00:00
-- url     : https://prove2.me/submissions/b8607068-065f-422d-bc94-70a301c25c8b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_4d.hex_17.Thm_Auto_aux_C_faaDiBruno_nonneg
public import Theorems.hex_a4.hex_01.Thm_Auto_aux_secondGaussianQ_contDiff
public import Theorems.hex_89.hex_ef.Thm_Auto_aux_secondGaussianQ_bound
public import Theorems.hex_98.hex_04.Thm_Auto_aux_secondGaussianS_contDiffAt
public import Theorems.hex_a0.hex_66.Thm_Auto_aux_secondGaussianS_bound
public import Theorems.hex_d4.hex_59.Thm_Auto_aux_secondGaussian_leibniz_majorant

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (c : ℝ) (phiHat : ℝ → ℂ)
    (mu lambda t nu : ℝ) (hc : 0 ≤ c) (hmu : 0 < mu) (hmulambda : mu ≤ lambda)
    (hlambda : lambda ≤ 1 / 2) (ht : Real.sqrt 3 / 2 ≤ t)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (xi : ℝ) (hxi : 1 / 2 ≤ |xi|) :
    ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖ ≤
      (2 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
        C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) * |xi|⁻¹ ^ 2 := by
  have hQ : ContDiff ℝ N (aux_secondGaussianQ phiHat mu lambda) :=
    aux_secondGaussianQ_contDiff N phiHat mu lambda hphi
  have hxi0 : xi ≠ 0 := by
    intro h
    subst xi
    norm_num at hxi
  have hS : ContDiffAt ℝ N (aux_secondGaussianS t nu) xi :=
    aux_secondGaussianS_contDiffAt N t nu xi ht hxi0
  have hA (l : ℕ) (_hl : l ≤ N) :
      0 ≤ 2 * c * (2 * Real.pi) ^ l * C_gaussianBumpEstimate l := by
    apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg <;> positivity
      · positivity
    · exact aux_C_gaussianBumpEstimate_nonneg l
  have hB (l : ℕ) (_hl : l ≤ N) : 0 ≤ C_faaDiBruno l :=
    aux_C_faaDiBruno_nonneg l
  have hQbound (l : ℕ) (hl : l ≤ N) :
      ‖iteratedDeriv l (aux_secondGaussianQ phiHat mu lambda) xi‖ ≤
        2 * c * (2 * Real.pi) ^ l * C_gaussianBumpEstimate l :=
    aux_secondGaussianQ_bound N l c phiHat mu lambda hc hmu hmulambda hlambda hphi hsupp
      hphiBound hl xi
  have hSbound (l : ℕ) (_hl : l ≤ N) :
      ‖iteratedDeriv l (aux_secondGaussianS t nu) xi‖ ≤
        C_faaDiBruno l * |xi|⁻¹ ^ 2 :=
    aux_secondGaussianS_bound l t nu xi hnu ht hxi
  have hmain := aux_secondGaussian_leibniz_majorant N (aux_secondGaussianQ phiHat mu lambda)
    (aux_secondGaussianS t nu) xi (|xi|⁻¹ ^ 2)
    (fun l => 2 * c * (2 * Real.pi) ^ l * C_gaussianBumpEstimate l)
    C_faaDiBruno hQ.contDiffAt hS (by positivity) hA hB hQbound hSbound
  calc
    ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖ ≤
        ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) *
          (2 * c * (2 * Real.pi) ^ l * C_gaussianBumpEstimate l) *
            C_faaDiBruno (N - l) * |xi|⁻¹ ^ 2 := by
      simpa only [secondGaussianMultiplier] using hmain
    _ = (2 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
        C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) * |xi|⁻¹ ^ 2 := by
      symm
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
end Auto

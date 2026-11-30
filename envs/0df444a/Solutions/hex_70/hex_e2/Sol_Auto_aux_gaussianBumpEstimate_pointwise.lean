-- Prove2me | solution 1 for Auto.aux_gaussianBumpEstimate_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:05:28.635758+00:00
-- url     : https://prove2.me/submissions/d8e7abac-2918-4772-9243-b2f2f6498d20

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset
public import Theorems.hex_ec.hex_4a.Thm_Auto_gaussianEstimate
public import Theorems.hex_d9.hex_52.Thm_Auto_aux_gaussianBumpEstimate_complexInverseGaussian_contDiff_at
public import Theorems.hex_73.hex_84.Thm_Auto_aux_gaussianBumpEstimate_scaledInverseGaussian_iteratedDeriv
public import Theorems.hex_8e.hex_c6.Thm_Auto_aux_gaussianBumpEstimate_qpow_eq_rpow

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (c mu : ℝ) (phiHat : ℝ → ℂ)
    (hc : 0 ≤ c) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (xi : ℝ) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ N *
        ‖iteratedDeriv N (gaussianBumpQuotient mu phiHat) xi‖ ≤
      c * C_gaussianBumpEstimate N := by
  let q : ℝ := (2 * Real.pi)⁻¹
  let Q : ℝ → ℂ := gaussianBumpQuotient mu phiHat
  let A : ℝ → ℂ := fun x => (((Auto.gaussian (mu * x))⁻¹ : ℝ) : ℂ)
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hQ : Q = A * phiHat := by
    funext x
    rfl
  have hA : ContDiff ℝ N A := by
    dsimp [A]
    have hlin : ContDiff ℝ N (fun x : ℝ => mu * x) := by fun_prop
    exact (aux_gaussianBumpEstimate_complexInverseGaussian_contDiff_at N).comp hlin
  have hQSupp : tsupport Q ⊆ tsupport phiHat := by
    rw [hQ]
    exact tsupport_mul_subset_right
  have hQDerivSupp : tsupport (iteratedDeriv N Q) ⊆ tsupport phiHat :=
    (aux_tsupport_iteratedDeriv_subset Q N).trans hQSupp
  have hgauss (m : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
      |iteratedDeriv m (fun y : ℝ => (Auto.gaussian y)⁻¹) x| ≤
        C_gaussianEstimate m :=
    gaussianEstimate m x hx
  have hC (m : ℕ) : 0 ≤ C_gaussianEstimate m := by
    exact (abs_nonneg (iteratedDeriv m (fun y : ℝ => (Auto.gaussian y)⁻¹) 0)).trans
      (hgauss m 0 (by norm_num))
  have hsum : ‖iteratedDeriv N Q xi‖ ≤
      c * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * C_gaussianEstimate i := by
    by_cases hmem : xi ∈ tsupport phiHat
    · have hxi : |xi| ≤ 1 := by
        have hinterval := hsupp hmem
        exact abs_le.2 hinterval
      have hAderiv (i : ℕ) : ‖iteratedDeriv i A xi‖ ≤ C_gaussianEstimate i := by
        have hscaled : |mu * xi| ≤ 1 := by
          calc
            |mu * xi| = |mu| * |xi| := abs_mul _ _
            _ = mu * |xi| := by rw [abs_of_nonneg hmu0]
            _ ≤ 1 * 1 := mul_le_mul hmu1 hxi (abs_nonneg _) zero_le_one
            _ = 1 := by ring
        rw [show A = fun x : ℝ => (((Auto.gaussian (mu * x))⁻¹ : ℝ) : ℂ) by rfl,
          aux_gaussianBumpEstimate_scaledInverseGaussian_iteratedDeriv]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hmupow : |mu ^ i| ≤ 1 := by
          rw [abs_of_nonneg (pow_nonneg hmu0 _)]
          exact pow_le_one₀ hmu0 hmu1
        calc
          |mu ^ i| * |iteratedDeriv i (fun y : ℝ => (Auto.gaussian y)⁻¹) (mu * xi)| ≤
              1 * C_gaussianEstimate i :=
            mul_le_mul hmupow (hgauss i (mu * xi) hscaled) (abs_nonneg _) zero_le_one
          _ = C_gaussianEstimate i := by ring
      rw [hQ, iteratedDeriv_mul hA.contDiffAt hphi.contDiffAt]
      calc
        ‖∑ i ∈ Finset.range (N + 1), (N.choose i : ℂ) *
            iteratedDeriv i A xi * iteratedDeriv (N - i) phiHat xi‖ ≤
            ∑ i ∈ Finset.range (N + 1), ‖(N.choose i : ℂ) *
              iteratedDeriv i A xi * iteratedDeriv (N - i) phiHat xi‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (N + 1),
            (N.choose i : ℝ) * C_gaussianEstimate i * c := by
          apply Finset.sum_le_sum
          intro i hi
          have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          rw [norm_mul, norm_mul, norm_natCast]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hAderiv i) (by positivity))
            (hphiBound (N - i) (Nat.sub_le _ _) xi)
            (norm_nonneg _) (mul_nonneg (by positivity) (hC i))
        _ = c * ∑ i ∈ Finset.range (N + 1),
            (N.choose i : ℝ) * C_gaussianEstimate i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    · have hzero : iteratedDeriv N Q xi = 0 := by
        apply Function.notMem_support.mp
        intro hsupport
        exact hmem (hQDerivSupp (subset_tsupport _ hsupport))
      rw [hzero, norm_zero]
      have hsumNonneg : 0 ≤ ∑ i ∈ Finset.range (N + 1),
          (N.choose i : ℝ) * C_gaussianEstimate i := by
        apply Finset.sum_nonneg
        intro i _
        exact mul_nonneg (by positivity) (hC i)
      exact mul_nonneg hc hsumNonneg
  calc
    ((2 * Real.pi)⁻¹ : ℝ) ^ N * ‖iteratedDeriv N Q xi‖ ≤
        q ^ N * (c * ∑ i ∈ Finset.range (N + 1),
          (N.choose i : ℝ) * C_gaussianEstimate i) := by
      simpa only [q] using mul_le_mul_of_nonneg_left hsum (pow_nonneg hq _)
    _ = c * C_gaussianBumpEstimate N := by
      rw [C_gaussianBumpEstimate, ← aux_gaussianBumpEstimate_qpow_eq_rpow]
      ring
end Auto

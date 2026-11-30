-- Prove2me | solution 1 for Auto.aux_phiJ_profile_to_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:28:56.892793+00:00
-- url     : https://prove2.me/submissions/67563312-1231-4900-8d46-28f0c0556e96

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_68.hex_59.Thm_Auto_aux_phiJ_qComplex_hasCompactSupport
public import Theorems.hex_8c.hex_62.Thm_Auto_aux_phiJ_qComplex_support_subset
public import Theorems.hex_8f.hex_44.Thm_Auto_aux_phiJ_qComplex_contDiff
public import Theorems.hex_57.hex_b5.Thm_Auto_aux_phiJ_q_complex_sq
public import Theorems.hex_f4.hex_c7.Thm_Auto_aux_phiJ_qComplex_iteratedDeriv_bound
public import Theorems.hex_e5.hex_8d.Thm_Auto_exists_real_even_schwartz_fourier_eq


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (theta p q : ℝ → ℝ) (thetaC pC : ℝ → ℂ) (K : Set ℝ) (C : ℝ)
    (hqdef : ∀ x, q x = √(2 * theta x ^ 2 - p x))
    (hrad : ∀ x, 0 ≤ 2 * theta x ^ 2 - p x)
    (hqcompact : HasCompactSupport q)
    (hqsmooth : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqeven : ∀ x, q (-x) = q x)
    (hqsupport : Function.support q ⊆ K)
    (hqderiv : ∀ m : ℕ, m < 3 → ∀ x, |iteratedDeriv m q x| ≤ C)
    (hthetaC : ∀ x, thetaC x = (theta x : ℂ))
    (hpC : ∀ x, pC x = (p x : ℂ)) :
    ∃ psi : SchwartzMap ℝ ℝ,
      (∀ x : ℝ,
        FourierTransform.fourier (fun y : ℝ => (psi y : ℂ)) x ^ 2 =
          2 * thetaC x ^ 2 - pC x) ∧
      (∀ x : ℝ, psi (-x) = psi x) ∧
      Function.support (FourierTransform.fourier (fun y : ℝ => (psi y : ℂ))) ⊆ K ∧
      (∀ m : ℕ, m < 3 → ∀ x : ℝ,
        ‖iteratedDeriv m
          (FourierTransform.fourier (fun y : ℝ => (psi y : ℂ))) x‖ ≤ C) := by
  obtain ⟨psi, hfourier, hpsieven⟩ :=
    exists_real_even_schwartz_fourier_eq (aux_phiJ_qComplex q)
      (aux_phiJ_qComplex_hasCompactSupport q hqcompact)
      (aux_phiJ_qComplex_contDiff q hqsmooth)
      (fun x => ⟨q x, rfl⟩)
      (fun x => by
        change (q (-x) : ℂ) = (q x : ℂ)
        rw [hqeven x])
  refine ⟨psi, ?_, hpsieven, ?_, ?_⟩
  · intro x
    rw [hfourier x]
    change (q x : ℂ) ^ 2 = _
    rw [aux_phiJ_q_complex_sq theta p q hqdef hrad x, hthetaC x, hpC x]
  · intro x hx
    apply aux_phiJ_qComplex_support_subset q K hqsupport
    apply Function.mem_support.mpr
    intro hzero
    exact (Function.mem_support.mp hx) (by rw [hfourier x, hzero])
  · intro m hm x
    have hF : FourierTransform.fourier (fun y : ℝ => (psi y : ℂ)) = aux_phiJ_qComplex q := by
      funext y
      exact hfourier y
    rw [hF]
    exact aux_phiJ_qComplex_iteratedDeriv_bound q hqsmooth C hqderiv m hm x
end Auto

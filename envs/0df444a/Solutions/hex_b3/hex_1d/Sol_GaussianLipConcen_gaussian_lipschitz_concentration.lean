-- Prove2me | solution 1 for GaussianLipConcen.gaussian_lipschitz_concentration
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:18:06.615133+00:00
-- url     : https://prove2.me/submissions/9bb479a3-668b-4a0c-b27a-eecba938c127

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_2b.hex_3b.Thm_GaussianLipConcen_gaussian_lipschitz_concentration_one_sided
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GaussianLipConcen
theorem _root_.solution {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hn : 0 < n) (hL : 0 < L) (hf : LipschitzWith L f) (t : ℝ) (ht : 0 < t) :
    let μ := stdGaussianE n
    (μ {x | t ≤ |f x - ∫ y, f y ∂μ|}).toReal ≤ 2 * exp (-t^2 / (2 * (L : ℝ)^2)) := by
  let μ := stdGaussianE n
  haveI : IsProbabilityMeasure μ := stdGaussianE_isProbabilityMeasure
  have h_neg_lip : LipschitzWith L (fun x => -f x) := hf.neg
  have h_union : {x : 𝔼 | t ≤ |f x - ∫ y, f y ∂μ|} ⊆
      {x | t ≤ f x - ∫ y, f y ∂μ} ∪ {x | t ≤ -(f x - ∫ y, f y ∂μ)} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    simp only [Set.mem_union, Set.mem_setOf_eq]
    rcases le_or_gt 0 (f x - ∫ y, f y ∂μ) with hpos | hneg
    · left; rwa [abs_of_nonneg hpos] at hx
    · right; rw [abs_of_neg hneg] at hx; linarith
  have h1 : (μ {x | t ≤ |f x - ∫ y, f y ∂μ|}).toReal ≤
      (μ ({x | t ≤ f x - ∫ y, f y ∂μ} ∪ {x | t ≤ -(f x - ∫ y, f y ∂μ)})).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h_union)
  have h2 : (μ ({x | t ≤ f x - ∫ y, f y ∂μ} ∪ {x | t ≤ -(f x - ∫ y, f y ∂μ)})).toReal ≤
      (μ {x | t ≤ f x - ∫ y, f y ∂μ}).toReal + (μ {x | t ≤ -(f x - ∫ y, f y ∂μ)}).toReal := by
    let A := {x : 𝔼 | t ≤ f x - ∫ y, f y ∂μ}
    let B := {x : 𝔼 | t ≤ -(f x - ∫ y, f y ∂μ)}
    rw [← ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)]
    apply ENNReal.toReal_mono
    · exact ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top μ B⟩
    · exact measure_union_le A B
  have h_pos := gaussian_lipschitz_concentration_one_sided hn hL hf t ht
  have h_neg_mean : ∫ y, -f y ∂μ = -∫ y, f y ∂μ := integral_neg f
  have h_neg : (μ {x | t ≤ -(f x - ∫ y, f y ∂μ)}).toReal ≤ exp (-t^2 / (2 * (L : ℝ)^2)) := by
    have h := gaussian_lipschitz_concentration_one_sided hn hL h_neg_lip t ht
    have h_eq : {x : 𝔼 | t ≤ -f x - ∫ y, -f y ∂μ} = {x | t ≤ -(f x - ∫ y, f y ∂μ)} := by
      ext x; simp only [Set.mem_setOf_eq, h_neg_mean]; ring_nf
    simp only [μ] at h h_eq ⊢
    convert h using 1
    exact congrArg (fun s => (stdGaussianE n s).toReal) h_eq.symm
  have h3 : (μ {x | t ≤ f x - ∫ y, f y ∂μ}).toReal + (μ {x | t ≤ -(f x - ∫ y, f y ∂μ)}).toReal ≤
      exp (-t^2 / (2 * (L : ℝ)^2)) + exp (-t^2 / (2 * (L : ℝ)^2)) := add_le_add h_pos h_neg
  calc (μ {x | t ≤ |f x - ∫ y, f y ∂μ|}).toReal
      ≤ (μ ({x | t ≤ f x - ∫ y, f y ∂μ} ∪ {x | t ≤ -(f x - ∫ y, f y ∂μ)})).toReal := h1
    _ ≤ (μ {x | t ≤ f x - ∫ y, f y ∂μ}).toReal + (μ {x | t ≤ -(f x - ∫ y, f y ∂μ)}).toReal := h2
    _ ≤ exp (-t^2 / (2 * (L : ℝ)^2)) + exp (-t^2 / (2 * (L : ℝ)^2)) := h3
    _ = 2 * exp (-t^2 / (2 * (L : ℝ)^2)) := by ring
end GaussianLipConcen

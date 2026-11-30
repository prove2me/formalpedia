-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.HermFam.nrm_smul_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:33:55.18921+00:00
-- url     : https://prove2.me/submissions/1e2e2384-f42f-4121-92d4-f78a25b81fb8

import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Mathlib
import Definitions.hex_16.hex_16.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountUpSt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory
open scoped ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace ReciprocityTheory.GeometryOfNumbersTheory
namespace HermFam
theorem _root_.solution (h : HermFam K V) (σ : K →+* ℂ) (c : K) (x : V) :
    h.nrm σ (c • x) = ‖σ c‖ * h.nrm σ x := by
  unfold HermFam.nrm
  have h2 : h.form σ (c • x) x = starRingEnd ℂ (σ c) * h.form σ x x := by
    rw [← h.conj_symm σ x (c • x), h.smul_right, map_mul, h.conj_symm σ x x]
  have h1 : h.form σ (c • x) (c • x) = ((‖σ c‖ ^ 2 : ℝ) : ℂ) * h.form σ x x := by
    rw [h.smul_right, h2, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, Complex.re_ofReal_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
end HermFam
end ReciprocityTheory.GeometryOfNumbersTheory

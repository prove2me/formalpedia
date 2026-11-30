-- Prove2me | solution 1 for Auto.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:01:13.032314+00:00
-- url     : https://prove2.me/submissions/d7064111-2591-4da3-bfc9-c5b3e85a5e74

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_3c.hex_ee.Thm_Auto_integral_prod_mul_conj_prod_eq_zero
public import Theorems.hex_7f.hex_b3.Thm_Auto_disjoint_coneSector_add_add
public import Theorems.hex_df.hex_74.Thm_Auto_disjoint_coneSector_outer_inner

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap
variable {a h : ℝ} {I₁ I₂ I₃ I₄ : Set ℝ}
namespace Auto
theorem _root_.solution {N : ℕ} {a h : ℝ} (ha : 0 < a) (hh : 0 < h) {I : Fin N → Set ℝ}
    (hsep : ∀ m n : Fin N, m < n → ∀ s ∈ I m, ∀ t ∈ I n, 2 * h ≤ t - s)
    (g : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ n, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (g n)) ξ)
      ⊆ coneSector a h (I n))
    {i j k l : Fin N} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    (∫ x, (g i x * g j x) * (starRingEnd ℂ) (g k x * g l x) = 0)
      ∧ (∫ x, (g i x * g l x) * (starRingEnd ℂ) (g j x * g k x) = 0) := by
  have h12 : ∀ s ∈ I i, ∀ t ∈ I j, 2 * h ≤ t - s := hsep i j hij
  have h23 : ∀ s ∈ I j, ∀ t ∈ I k, 2 * h ≤ t - s := hsep j k hjk
  have h34 : ∀ s ∈ I k, ∀ t ∈ I l, 2 * h ≤ t - s := hsep k l hkl
  constructor
  · exact integral_prod_mul_conj_prod_eq_zero (g i) (g j) (g k) (g l)
      (hsupp i) (hsupp j) (hsupp k) (hsupp l)
      (disjoint_coneSector_add_add ha hh h12 h23 h34)
  · exact integral_prod_mul_conj_prod_eq_zero (g i) (g l) (g j) (g k)
      (hsupp i) (hsupp l) (hsupp j) (hsupp k)
      (disjoint_coneSector_outer_inner ha hh h12 h23 h34)
end Auto

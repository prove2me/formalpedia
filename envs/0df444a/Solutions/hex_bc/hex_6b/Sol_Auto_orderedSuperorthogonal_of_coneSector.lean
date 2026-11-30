-- Prove2me | solution 1 for Auto.orderedSuperorthogonal_of_coneSector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:07:33.58845+00:00
-- url     : https://prove2.me/submissions/7c059d68-4dc1-459d-b37e-62f444704c0f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_56.hex_bc.Thm_Auto_lemma_3_1
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self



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
theorem _root_.solution {N : ℕ} {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    {I : Fin N → Set ℝ}
    (hsep : ∀ m n : Fin N, m < n → ∀ s ∈ I m, ∀ t ∈ I n, 2 * h ≤ t - s)
    (g : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ n, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (g n)) ξ)
      ⊆ coneSector a h (I n)) :
    OrderedSuperorthogonal (MeasureTheory.volume : MeasureTheory.Measure
      (EuclideanSpace ℝ (Fin 3))) (fun n x ↦ g n x) where
  memLp n := (g n).memLp 4 _
  vanishA i j k l hij hjk hkl := by
    have h := (lemma_3_1 ha hh hsep g hsupp hij hjk hkl).1
    rw [← h]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [map_mul]
    ring
  vanishB i j k l hij hjk hkl := by
    have h := (lemma_3_1 ha hh hsep g hsupp hij hjk hkl).2
    rw [← h]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [map_mul]
    ring
end Auto

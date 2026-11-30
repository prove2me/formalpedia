-- Prove2me | solution 1 for Auto.integrable_normSq_sum_bigU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:57:32.155751+00:00
-- url     : https://prove2.me/submissions/03842c95-8e11-45e4-a4a1-3d38f17d6163

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_1a.hex_ad.Thm_Auto_integrable_bigU_mul_conj_bigU
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self


attribute [local simp] Auto.psiScaled_apply

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
namespace Auto
theorem _root_.solution {α : Type*} [MeasurableSpace α] {M : ℕ} {μ : Measure α}
    {f : Fin M → α → ℂ} (hf : ∀ n, MemLp (f n) 4 μ) (L : ℕ) :
    Integrable (fun x ↦ ‖∑ s ∈ Finset.range L, bigU f s x‖ ^ 2) μ := by
  have h := (integrable_finsetSum (Finset.range L)
    (fun s (_ : s ∈ Finset.range L) ↦ integrable_finsetSum (Finset.range L)
      fun s' (_ : s' ∈ Finset.range L) ↦ integrable_bigU_mul_conj_bigU hf s s')).re
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only []
  rw [← Finset.sum_mul_sum, ← map_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [-Complex.ofReal_pow]
end Auto

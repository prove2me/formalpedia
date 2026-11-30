-- Prove2me | solution 1 for Auto.phaseNorms_phaseFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:56:15.27535+00:00
-- url     : https://prove2.me/submissions/9323622a-c996-430b-ba2a-896b67f9623f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_3a.hex_0e.Thm_Auto_norm_eZ
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_de.hex_cb.Thm_Auto_conj_eZ_mul
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) (θ : ℝ) :
    phaseNorms μ (phaseFamily f θ) = phaseNorms μ f := by
  ext t
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun n ↦ c n * eZ (n : ℤ) θ, fun n ↦ by
      rw [norm_mul, hc n, norm_eZ, mul_one], ?_⟩
    congr 1
    funext x
    exact Finset.sum_congr rfl fun n _ ↦ by unfold phaseFamily; ring
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun n ↦ c n * conj (eZ (n : ℤ) θ), fun n ↦ by
      rw [norm_mul, hc n, RCLike.norm_conj, norm_eZ, mul_one], ?_⟩
    congr 1
    funext x
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    unfold phaseFamily
    rw [mul_assoc, ← mul_assoc (conj (eZ (n : ℤ) θ)), conj_eZ_mul, one_mul]
end Auto

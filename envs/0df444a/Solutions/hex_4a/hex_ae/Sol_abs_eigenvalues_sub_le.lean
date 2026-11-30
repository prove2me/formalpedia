-- Prove2me | solution 1 for abs_eigenvalues_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:18.380077+00:00
-- url     : https://prove2.me/submissions/b5b34742-9a0f-40c8-9aba-20f143fc8184

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_71.hex_cf.Thm_eigenvalues_sub_norm_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T : F →ₗ[ℂ] F}
theorem _root_.solution {S T : F →L[ℂ] F} (hS : (S : F →ₗ[ℂ] F).IsSymmetric)
    (hT : (T : F →ₗ[ℂ] F).IsSymmetric) (hn : finrank ℂ F = n) (k : Fin n) :
    |hS.eigenvalues hn k - hT.eigenvalues hn k| ≤ ‖S - T‖ := by
  have h1 := eigenvalues_sub_norm_le hS hT hn k
  have h2 := eigenvalues_sub_norm_le hT hS hn k
  rw [norm_sub_rev] at h2
  rw [abs_le]; constructor <;> linarith

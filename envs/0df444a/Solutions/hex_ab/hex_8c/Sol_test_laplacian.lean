-- Prove2me | solution 1 for test_laplacian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:07.757115+00:00
-- url     : https://prove2.me/submissions/a4ab9058-39ef-4602-921d-94c0ba9b3332

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a1.hex_b2.Thm_laplacian_eq_fderiv_fderiv_real
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add
public import Theorems.hex_d9.hex_3f.Thm_laplacian_eq_zero_of_not_mem_tsupport

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {ψ : ℂ → ℝ}
theorem _root_.solution (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    Laplacian.laplacian ψ ∈ testFunctions (ball (0 : ℂ) 1) := by
  have hsupp : Function.support (Laplacian.laplacian ψ) ⊆ tsupport ψ := fun z hz => by
    by_contra h; exact hz (laplacian_eq_zero_of_not_mem_tsupport h)
  refine ⟨?_, hψ.2.1.mono' hsupp,
    (closure_minimal hsupp (isClosed_tsupport ψ)).trans hψ.2.2⟩
  have e : Laplacian.laplacian ψ = fun z => fderiv ℝ (fderiv ℝ ψ) z 1 1 +
      fderiv ℝ (fderiv ℝ ψ) z Complex.I Complex.I := by
    funext z; exact laplacian_eq_fderiv_fderiv_real ψ z
  rw [e]
  have h1 := hψ.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have h2 := h1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact ((h2.clm_apply contDiff_const).clm_apply contDiff_const).add
    ((h2.clm_apply contDiff_const).clm_apply contDiff_const)

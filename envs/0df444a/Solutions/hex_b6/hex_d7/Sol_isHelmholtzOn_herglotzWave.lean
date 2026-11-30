-- Prove2me | solution 1 for isHelmholtzOn_herglotzWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:36:43.889944+00:00
-- url     : https://prove2.me/submissions/c4d64c33-aaa3-4bd5-9038-588f7b19f4ba

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_c3.hex_eb.Thm_contDiff_herglotzWave
public import Theorems.hex_33.hex_41.Thm_fderiv_fderiv_herglotzWave
public import Theorems.hex_58.hex_ee.Thm_herglotzPhase_sq_add

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (a : CircFun) (Ω : Set ℂ) :
    IsHelmholtzOn k (herglotzWave k a) Ω := by
  refine ⟨(contDiff_herglotzWave k a).contDiffOn, fun z _ => ?_⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_fderiv_herglotzWave, fderiv_fderiv_herglotzWave, ← map_add, mul_assoc, mul_assoc,
    ← mul_add, herglotzPhase_sq_add, mul_smul_comm, mul_one, map_smul, herglotzWave, smul_eq_mul]
  ring

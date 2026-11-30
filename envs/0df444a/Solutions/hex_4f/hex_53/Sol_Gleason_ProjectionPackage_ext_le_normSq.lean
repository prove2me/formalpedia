-- Prove2me | solution 1 for Gleason.ProjectionPackage.ext_le_normSq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:14:40.826591+00:00
-- url     : https://prove2.me/submissions/7c2302a7-2a0d-401d-9d07-1ff645313cbb

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_68.hex_bc.Thm_Gleason_ProjectionPackage_ext_zero
public import Theorems.hex_6d.hex_88.Thm_Gleason_ProjectionPackage_norm_inv_smul_self
public import Theorems.hex_0e.hex_0a.Thm_Gleason_ProjectionPackage_frame_le_one
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.invSqrtTwo_re
attribute [local simp] Gleason.invSqrtTwo_im
attribute [local simp] Gleason.conj_invSqrtTwo
attribute [local simp] Gleason.ProjectionPackage.ext_zero

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution (v : EuclideanSpace ℂ (Fin N)) : OP.ext v ≤ ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  calc OP.ext v ≤ ‖v‖ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (OP.frame_le_one (norm_inv_smul_self hv)) (by positivity)
    _ = ‖v‖ ^ 2 := mul_one _
end Gleason.ProjectionPackage

-- Prove2me | solution 1 for Gleason.ProjectionPackage.ext_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:14:32.324467+00:00
-- url     : https://prove2.me/submissions/e092aff6-7380-498f-bf70-b011763f650c

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_68.hex_bc.Thm_Gleason_ProjectionPackage_ext_zero
public import Theorems.hex_6d.hex_88.Thm_Gleason_ProjectionPackage_norm_inv_smul_self
public import Theorems.hex_50.hex_4c.Thm_Gleason_ProjectionPackage_frame_nonneg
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
theorem _root_.solution (v : EuclideanSpace ℂ (Fin N)) : 0 ≤ OP.ext v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  exact mul_nonneg (by positivity) (OP.frame_nonneg (norm_inv_smul_self hv))
end Gleason.ProjectionPackage

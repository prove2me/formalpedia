-- Prove2me | solution 1 for Gleason.ProjectionPackage.ext_parallelogram_plane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:48:26.438453+00:00
-- url     : https://prove2.me/submissions/639a1077-a47d-4223-b6a4-8320ac3b3f65

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_68.hex_bc.Thm_Gleason_ProjectionPackage_ext_zero
public import Theorems.hex_87.hex_43.Thm_Gleason_ProjectionPackage_ext_plane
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
theorem _root_.solution (hreg : IsRealPlaneRegular OP.frame)
    {x y : EuclideanSpace ℂ (Fin N)} (hxy : Orthonormal ℂ ![x, y]) (a b a' b' : ℂ) :
    OP.ext ((a + a') • x + (b + b') • y) + OP.ext ((a - a') • x + (b - b') • y)
      = 2 * OP.ext (a • x + b • y) + 2 * OP.ext (a' • x + b' • y) := by
  simp only [OP.ext_plane hreg hxy, Complex.sq_norm, Complex.normSq_apply, map_add, map_sub,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring
end Gleason.ProjectionPackage

-- Prove2me | solution 1 for Gleason.ProjectionPackage.p_smul_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:49:36.442806+00:00
-- url     : https://prove2.me/submissions/f53e3e6d-a3de-4004-83db-0f4287133efc

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Theorems.hex_b9.hex_52.Thm_Gleason_ProjectionPackage_p_zero
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply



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
theorem _root_.solution {l : ℝ} (hl : l = 0 ∨ l = 1) (b : EuclideanSpace ℂ (Fin N)) :
    OP.p (l • rankOne b) = l * OP.frame b := by
  rcases hl with rfl | rfl
  · simp [OP.p_zero]
  · simp [frame]
end Gleason.ProjectionPackage

-- Prove2me | solution 1 for Gleason.ProjectionPackage.isQuadraticLike_ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:20.321721+00:00
-- url     : https://prove2.me/submissions/9b7c72ab-dbf4-43aa-8bf4-9d01e50fd51f

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_2e.hex_03.Thm_Gleason_ProjectionPackage_ext_smul
public import Theorems.hex_bb.hex_63.Thm_Gleason_ProjectionPackage_ext_nonneg
public import Theorems.hex_4f.hex_53.Thm_Gleason_ProjectionPackage_ext_le_normSq
public import Theorems.hex_ec.hex_98.Thm_Gleason_ProjectionPackage_ext_parallelogram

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
theorem _root_.solution (hreg : IsRealPlaneRegular OP.frame) : IsQuadraticLike OP.ext :=
  ⟨OP.ext_smul, OP.ext_parallelogram hreg, OP.ext_nonneg, OP.ext_le_normSq⟩
end Gleason.ProjectionPackage

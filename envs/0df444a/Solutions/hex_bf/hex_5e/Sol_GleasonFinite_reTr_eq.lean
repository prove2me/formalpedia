-- Prove2me | solution 1 for GleasonFinite.reTr_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:27.03987+00:00
-- url     : https://prove2.me/submissions/f3bd38e5-8e7d-4905-9dfe-93914a2c6641

module
public import Definitions.hex_59.hex_be.Def_GleasonFinite_Defs
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_40.hex_83.Def_GleasonFinite_Bridge
public import Theorems.hex_dd.hex_c2.Thm_GleasonFinite_toMat_apply

set_option autoImplicit false
@[expose] public section
public section
open LeanEval.Analysis Module
open scoped ComplexOrder
open GleasonFinite
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]
namespace GleasonFinite
theorem _root_.solution (A : H →L[ℂ] H) : reTr A = ((toMat A).trace).re := by
  rw [reTr, toMat_apply, LinearMap.trace_eq_matrix_trace ℂ (stdOrthonormalBasis ℂ H).toBasis]
end GleasonFinite

-- Prove2me | solution 1 for Gleason.rankOne_smul_of_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:20:41.365974+00:00
-- url     : https://prove2.me/submissions/2c82b231-bcdc-4cc9-9d6e-925329988afa

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {c : ℂ} (hc : ‖c‖ = 1) (v : EuclideanSpace ℂ (Fin N)) :
    rankOne (c • v) = rankOne v := by
  have hcc : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  rw [rankOne, rankOne]
  change vecMulVec (c • ⇑v) (star (c • ⇑v)) = _
  rw [star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, Complex.star_def, hcc, one_smul]
end Gleason

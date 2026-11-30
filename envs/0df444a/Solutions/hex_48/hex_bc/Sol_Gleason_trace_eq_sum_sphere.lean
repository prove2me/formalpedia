-- Prove2me | solution 1 for Gleason.trace_eq_sum_sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:52:43.201115+00:00
-- url     : https://prove2.me/submissions/02c6baac-1e37-409c-a0ae-6871e66b6531

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Theorems.hex_fd.hex_41.Thm_Gleason_star_single_dotProduct_mulVec_single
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
theorem _root_.solution (A : Matrix (Fin N) (Fin N) ℂ) :
    A.trace = ∑ i, star (⇑(EuclideanSpace.single i (1 : ℂ)))
      ⬝ᵥ (A *ᵥ ⇑(EuclideanSpace.single i (1 : ℂ))) := by
  simp only [star_single_dotProduct_mulVec_single, Matrix.trace, Matrix.diag_apply]
end Gleason

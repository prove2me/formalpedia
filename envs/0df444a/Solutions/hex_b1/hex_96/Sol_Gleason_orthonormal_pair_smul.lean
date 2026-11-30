-- Prove2me | solution 1 for Gleason.orthonormal_pair_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:53:27.58207+00:00
-- url     : https://prove2.me/submissions/c9055388-7fee-4d6a-9f4a-c56f751d4241

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_a4.hex_22.Thm_Gleason_orthonormal_pair_iff

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {x y : EuclideanSpace ℂ (Fin N)} (h : Orthonormal ℂ ![x, y])
    {e : ℂ} (he : ‖e‖ = 1) : Orthonormal ℂ ![x, e • y] := by
  rw [orthonormal_pair_iff] at h ⊢
  refine ⟨h.1, ?_, ?_⟩
  · rw [norm_smul, he, one_mul, h.2.1]
  · rw [inner_smul_right, h.2.2, mul_zero]
end Gleason

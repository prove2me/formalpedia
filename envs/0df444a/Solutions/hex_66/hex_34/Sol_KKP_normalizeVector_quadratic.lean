-- Prove2me | solution 1 for KKP.normalizeVector_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:00:40.00884+00:00
-- url     : https://prove2.me/submissions/b94573d6-3abc-46b5-8e0c-be7d9668da3f

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Theorems.hex_20.hex_d5.Thm_KKP_normalizeVector_bilinear

set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (u : n → ℝ) (hu : 0 ≤ u ⬝ᵥ u) :
    normalizeVector u ⬝ᵥ A *ᵥ normalizeVector u = (u ⬝ᵥ A *ᵥ u) / (u ⬝ᵥ u) := by
  rw [normalizeVector_bilinear, ← pow_two, Real.sq_sqrt hu]
end KKP

-- Prove2me | solution 1 for WeakCosmicCensorship.ginv3_symm
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:20:31.192647+00:00
-- url     : https://prove2.me/submissions/9174bed1-be10-4ad7-a06b-3bb75acd4866

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

open WeakCosmicCensorship

/-- The inverse of a symmetric matrix is symmetric. -/
theorem solution (h : Field3) (x : Coords3) (_hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (d e : Fin 3) :
    ginv3 h x d e = ginv3 h x e d := by
  have hT : Matrix.transpose (h x) = h x := by
    ext a b
    exact hsym b a
  calc ginv3 h x d e = ((h x)⁻¹) d e := rfl
    _ = (Matrix.transpose (h x))⁻¹ d e := by rw [hT]
    _ = Matrix.transpose ((h x)⁻¹) d e := by rw [Matrix.transpose_nonsing_inv]
    _ = ((h x)⁻¹) e d := rfl
    _ = ginv3 h x e d := rfl


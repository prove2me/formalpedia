-- Prove2me | solution 1 for WorldLine.causal_type_invariant
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:55:14.760067+00:00
-- url     : https://prove2.me/submissions/b64f9eec-5ad9-4e18-bc15-2b30e2de1289

import Definitions.hex_04.hex_fd.Def_WorldLine

open WorldLine Matrix

theorem solution (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsLorentz A)
    (u : Sp) : (IsTimelike u → IsTimelike (A.mulVec u)) ∧
      (IsNull u → IsNull (A.mulVec u)) := by
  have quadratic (v : Sp) : mink v v = v ⬝ᵥ (etaM *ᵥ v) := by
    simp [mink, etaM, minkDiag, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ]
    ring
  have preserve : mink (A.mulVec u) (A.mulVec u) = mink u u := by
    change Aᵀ * etaM * A = etaM at hA
    rw [quadratic (A.mulVec u), quadratic u, Matrix.dotProduct_mulVec,
      Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hA]
  constructor
  · intro h
    simpa only [IsTimelike, preserve] using h
  · intro h
    simpa only [IsNull, preserve] using h

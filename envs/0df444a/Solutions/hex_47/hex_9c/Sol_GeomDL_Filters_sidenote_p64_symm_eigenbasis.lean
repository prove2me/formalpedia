-- Prove2me | solution 1 for GeomDL.Filters.sidenote_p64_symm_eigenbasis
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:37:40.796824+00:00
-- url     : https://prove2.me/submissions/5bf0eca4-322d-449d-94b3-22d4b837ad11

import Mathlib
import Definitions.hex_fa.hex_a1.Def_GeomDL_Filters_Defs

open Matrix

theorem solution {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsSymm) :
    (GeomDL.Filters.lap W).IsSymm ∧
      ∃ Φ ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ lam : Fin n → ℝ,
        GeomDL.Filters.lap W = Φ * Matrix.diagonal lam * Φᵀ := by
  have hS : (GeomDL.Filters.lap W).IsSymm := by
    unfold GeomDL.Filters.lap SpectralSparsify.Sampling.lapMat SpectralSparsify.Sampling.degMat
      SpectralSparsify.Sampling.adjMat
    refine (isSymm_diagonal _).sub ?_
    exact hW
  refine ⟨hS, ?_⟩
  have hH : (GeomDL.Filters.lap W).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS.eq
  refine ⟨(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), hH.eigenvectorUnitary.2,
    hH.eigenvalues, ?_⟩
  conv_lhs => rw [hH.spectral_theorem]
  simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

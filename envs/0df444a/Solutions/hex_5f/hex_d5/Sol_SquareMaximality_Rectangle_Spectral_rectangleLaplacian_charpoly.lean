-- Prove2me | solution 1 for SquareMaximality.Rectangle.Spectral.rectangleLaplacian_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:08:22.026257+00:00
-- url     : https://prove2.me/submissions/455485c0-d8b6-4db6-a643-5a4eadeee554

import Definitions.hex_6e.hex_f1.Def_SquareMaximality_Rectangle_ProductInputs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Theorems.hex_2a.hex_59.Thm_SquareMaximality_Rectangle_Spectral_rectangleLaplacian_toMatrix_cosine

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Spectral
open SimpleGraph
open Product
open Module
open scoped Matrix TensorProduct
noncomputable section
attribute [local instance] SquareMaximality.Rectangle.Spectral.pathAdjDecidable
attribute [local instance] SquareMaximality.Rectangle.Spectral.rectangleAdjDecidable
namespace SquareMaximality.Rectangle.Spectral
theorem _root_.solution {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    ((pathGraph a □ pathGraph t).lapMatrix ℝ).charpoly =
      ∏ jk : Fin a × Fin t,
        (Polynomial.X - Polynomial.C (eigenvalue a t jk.1 jk.2)) := by
  classical
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix
    (Matrix.toLin' ((pathGraph a □ pathGraph t).lapMatrix ℝ))
    (rectangleCosineBasis a t ha ht), rectangleLaplacian_toMatrix_cosine ha ht,
    Matrix.charpoly_diagonal]
end SquareMaximality.Rectangle.Spectral

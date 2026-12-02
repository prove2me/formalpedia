-- Prove2me | solution 1 for SquareMaximality.Rectangle.Spectral.rectangularSpectralCofactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:11:33.384307+00:00
-- url     : https://prove2.me/submissions/cb310412-c751-43a2-8ae5-1d494e7b552f

import Definitions.hex_6e.hex_f1.Def_SquareMaximality_Rectangle_ProductInputs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Theorems.hex_22.hex_73.Thm_SquareMaximality_Rectangle_Spectral_tauRect_eq_fullSpectralTreeProduct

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
theorem _root_.solution
    (hMatrixTree : RectangleCofactorInput) :
    ProductInputs.RectangularSpectralCofactorInput := by
  intro a t ha ht
  have hcofactor :=
    hMatrixTree a t ha ht (ProductInputs.cornerRoot a t ha ht)
  calc
    (((rectangleReducedLapMatrix a t
        (ProductInputs.cornerRoot a t ha ht)).det : ℤ) : ℝ) =
        (tauRect a t : ℝ) := by exact_mod_cast hcofactor.symm
    _ = fullSpectralTreeProduct a t :=
      tauRect_eq_fullSpectralTreeProduct hMatrixTree ha ht
end SquareMaximality.Rectangle.Spectral

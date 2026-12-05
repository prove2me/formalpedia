-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisJRat.map_scalar_val
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:50:56.057431+00:00
-- url     : https://prove2.me/submissions/c549266f-04c9-4ec5-80db-361cc01ff5b2

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisJRat
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (f : E →+* R) (e : Eˣ) :
    ((Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.scalar (ι ⊕ ι) e) : GL (ι ⊕ ι) R) :
      Matrix (ι ⊕ ι) (ι ⊕ ι) R) = (f e) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) := by
  ext a b
  rw [Matrix.GeneralLinearGroup.map_apply]
  by_cases h : a = b
  · subst h; simp [Matrix.GeneralLinearGroup.scalar]
  · simp [Matrix.GeneralLinearGroup.scalar, h]

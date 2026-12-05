-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisJRat.fix_aux
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:05:39.364866+00:00
-- url     : https://prove2.me/submissions/2e8efdb6-c6b0-4131-bedb-89060b48a35c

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
theorem solution (A : Ad E R) (d b c a : R) (hc : d * A.σ c = c) (hda : d * A.σ a = a) (hb : a * b = 1) :
    A.σ (b * c) = b * c := by
  have hσ : A.σ a * A.σ b = 1 := by rw [← map_mul, hb, map_one]
  rw [map_mul]
  linear_combination b * hc + A.σ c * b * d * hσ - A.σ c * A.σ b * b * hda - A.σ c * A.σ b * hb

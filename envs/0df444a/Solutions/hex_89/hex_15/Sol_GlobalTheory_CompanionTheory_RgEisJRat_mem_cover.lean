-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisJRat.mem_cover
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:05:54.436903+00:00
-- url     : https://prove2.me/submissions/8406e49a-f30a-4a85-9304-0fb49d9f9256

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
theorem solution (A : Ad E R) (ν : 𝔸[F] →+* R) (x : Rˣ × GL (ι ⊕ ι) 𝔸[F]) :
    x ∈ cover A ν ι ↔ (x.1 : R) * A.σ (x.1 : R) *
      ν ((Matrix.GeneralLinearGroup.det x.2 : 𝔸[F]ˣ) : 𝔸[F]) = 1 := by
  unfold cover
  rw [MonoidHom.mem_ker, Units.ext_iff]
  simp [MonoidHom.mul_apply]

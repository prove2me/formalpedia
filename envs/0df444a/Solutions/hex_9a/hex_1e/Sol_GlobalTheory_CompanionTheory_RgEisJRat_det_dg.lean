-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisJRat.det_dg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:45:34.832581+00:00
-- url     : https://prove2.me/submissions/5a77d271-e4bb-411b-b30b-8d7c8801ad2e

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
import Theorems.hex_65.hex_07.Thm_GlobalTheory_CompanionTheory_RgEisJRat_det_two
import Theorems.hex_14.hex_6b.Thm_GlobalTheory_CompanionTheory_RgEisJRat_dg_val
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
variable {R S : Type} [CommRing R] [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (i : ι) (hi : ∀ x, x = i) (x : Rˣ) :
    Matrix.GeneralLinearGroup.det (dg ι x) = x := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, det_two i hi, dg_val]
  simp

-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.EisSec.tri_cont
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:47:30.572721+00:00
-- url     : https://prove2.me/submissions/affc7211-0bdf-4d59-9b72-40c11bb5e882

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {K : Type} [CommRing K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution {T : Type} [TopologicalSpace T] [TopologicalSpace K] {f g : T → K} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun p => (tri (f p) (g p) : Matrix (ι ⊕ ι) (ι ⊕ ι) K) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all

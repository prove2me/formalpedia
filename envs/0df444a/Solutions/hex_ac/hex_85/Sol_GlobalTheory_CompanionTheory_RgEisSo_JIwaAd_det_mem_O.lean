-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisSo.JIwaAd.det_mem_O
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:52:49.556993+00:00
-- url     : https://prove2.me/submissions/0b8b12ff-3e08-4c70-914b-f2bcb33f37ea

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_5f.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapMemKGL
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
open PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisSo GlobalTheory.CompanionTheory.RgEisSo.JIwaAd
variable {E R : Type} [Field E] [CommRing R] (A : Ad E R)
variable {n : Type} [Fintype n] [DecidableEq n]
theorem solution {M : Matrix n n R} (h : ∀ r c, M r c ∈ A.O) : M.det ∈ A.O := by
  rw [Matrix.det_apply']
  exact A.O.sum_mem fun s _ => A.O.mul_mem (intCast_mem _ _) (A.O.prod_mem fun m _ => h _ _)

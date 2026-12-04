-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisSec.tri_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:26:26.486484+00:00
-- url     : https://prove2.me/submissions/74aeca65-6713-44e2-ad90-dfa629723f98

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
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
namespace GlobalTheory.CompanionTheory.EisSec
theorem _root_.solution {i : ι} (hi : ∀ x, x = i) (a b : K) : (tri a b : Matrix (ι ⊕ ι) (ι ⊕ ι) K).det = a := by
  haveI : Unique ι := ⟨⟨i⟩, fun x => hi x⟩
  rw [tri, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique, Matrix.det_one, mul_one]
  rfl
end GlobalTheory.CompanionTheory.EisSec

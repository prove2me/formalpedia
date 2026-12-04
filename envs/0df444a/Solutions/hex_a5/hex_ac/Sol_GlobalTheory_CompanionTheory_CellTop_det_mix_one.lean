-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellTop.det_mix_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:28:59.893478+00:00
-- url     : https://prove2.me/submissions/833502bd-61b3-4210-9270-5245f3501012

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_3d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitOfRetract
import Theorems.hex_99.hex_9a.Thm_GlobalTheory_CompanionTheory_CellTop_det_mix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellTop
open scoped Matrix
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
namespace GlobalTheory.CompanionTheory.CellTop
theorem _root_.solution {e : R} (hee : e * e = e) (C : Matrix n n R) :
    ((1 - e) • (1 : Matrix n n R) + e • C).det = 1 - e + e * C.det := by
  rw [add_comm, det_mix e hee, Matrix.det_one]
  ring
end GlobalTheory.CompanionTheory.CellTop

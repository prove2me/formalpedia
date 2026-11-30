-- Prove2me | solution 1 for GlobalTheory.UnitaryGen.isUnit_det_cT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:14:43.120888+00:00
-- url     : https://prove2.me/submissions/61297cf3-5b8e-437a-911c-e0a104fededc

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_bf.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinUnitaryGroupHermitianLocalEqTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
noncomputable section
open GlobalTheory GlobalTheory.UnitaryGen
variable {R : Type} [CommRing R] (s : R →+* R)
namespace GlobalTheory.UnitaryGen
theorem _root_.solution {n : ℕ} {Q : Matrix (Fin n) (Fin n) R} (hQ : IsUnit Q.det) : IsUnit (cT s Q).det := by
  rw [cT, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact hQ.map s
end GlobalTheory.UnitaryGen

-- Prove2me | solution 1 for GlobalTheory.HomCover.dot_eq_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:15:04.33601+00:00
-- url     : https://prove2.me/submissions/c8b03d20-a015-4227-9d3c-77b0373b7a95

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_33.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DifferentSmulMemOfTraceIntegral
import Definitions.hex_8e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeCoveringOfTraceDualLowerBoundStatement
import Definitions.hex_9c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HilbertSchmidtLowerBoundInverseDifferentStatement
import Definitions.hex_41.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsTer
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticePairVolumeBounds
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply



set_option autoImplicit false
open Formalism.HN Formalism.HermitianLatticesTheory Matrix NumberField Finset
open GlobalTheory GlobalTheory.HomCover
namespace GlobalTheory.HomCover
theorem _root_.solution {R : Type} [CommRing R] {a b : ℕ} (f y : Fin b × Fin a → R) :
    f ⬝ᵥ y = Matrix.trace (toMat y * (toMat f)ᵀ) := by
  simp [dotProduct, Matrix.trace, Matrix.mul_apply, toMat, Fintype.sum_prod_type, mul_comm]
end GlobalTheory.HomCover

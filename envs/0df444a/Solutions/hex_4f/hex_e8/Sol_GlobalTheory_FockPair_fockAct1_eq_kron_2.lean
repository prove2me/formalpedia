-- Prove2me | solution 2 for GlobalTheory.FockPair.fockAct1_eq_kron
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:21:26.306083+00:00
-- url     : https://prove2.me/submissions/5ebd686e-9d9b-4bd6-8e70-231c1c1fc558

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_e3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockQuadraticActionMapLieBracketStatement
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActDualPairCommutingLieActions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH
open scoped Kronecker
open GlobalTheory GlobalTheory.FockPair
theorem solution (p q r s : ℕ) (Y : Mat p q) :
    fockAct1 p q r s Y = omAct p q r s (Y ⊗ₖ (1 : Mat r s)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

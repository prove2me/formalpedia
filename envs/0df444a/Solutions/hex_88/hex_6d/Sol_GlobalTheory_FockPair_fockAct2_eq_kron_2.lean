-- Prove2me | solution 2 for GlobalTheory.FockPair.fockAct2_eq_kron
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:21:26.140715+00:00
-- url     : https://prove2.me/submissions/7de4c90d-70ec-4161-afe7-abeb8362d8cf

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
theorem solution (p q r s : ℕ) (Z : Mat r s) :
    fockAct2 p q r s Z = omAct p q r s ((1 : Mat p q) ⊗ₖ Z) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

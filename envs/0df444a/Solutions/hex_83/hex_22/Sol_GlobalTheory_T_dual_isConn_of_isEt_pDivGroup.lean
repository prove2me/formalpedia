-- Prove2me | solution 1 for GlobalTheory.T.dual_isConn_of_isEt_pDivGroup
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:02:15.211699+00:00
-- url     : https://prove2.me/submissions/17c3cdf8-d308-4624-9476-0df4ba687cc8

import Mathlib
import Definitions.hex_b4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualIsConnOfIsEtPDivGroup
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_21.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualIsConnOfIsEtPDivGroupStatement
import Theorems.hex_09.hex_5f.Thm_GlobalTheory_PDivGroup_dual_isConn_of_isEt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k), G.IsEt → G.dual.IsConn := by
  first | exact @GlobalTheory.PDivGroup.dual_isConn_of_isEt | (intros; apply GlobalTheory.PDivGroup.dual_isConn_of_isEt <;> all_goals assumption)

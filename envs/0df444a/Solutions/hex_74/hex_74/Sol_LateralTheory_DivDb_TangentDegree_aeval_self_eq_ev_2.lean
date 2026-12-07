-- Prove2me | solution 2 for LateralTheory.DivDb.TangentDegree.aeval_self_eq_ev
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:25:53.110487+00:00
-- url     : https://prove2.me/submissions/c7e89659-496b-4d95-b409-4b8894439a57

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_0c.hex_5f.Def_Development_EtaleCohomology_DivisorCycles_TangentDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TangentDegree
open LateralTheory.DivDb
variable {C : Type} [Field C]
theorem solution {N : ℕ} (x : Mat C N) (f : MP C N) :
    MvPolynomial.aeval (fun p : Fin N × Fin N => x p.1 p.2) f = ev x f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

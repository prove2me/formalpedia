-- Prove2me | solution 2 for GlobalTheory.PDA.PDPoly.der_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:32:22.147871+00:00
-- url     : https://prove2.me/submissions/f96b605a-fe34-4708-8e2a-93d3bcf45ad6

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_82.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniqueIsConnOfLift_a61e269281e73a94
import Definitions.hex_30.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerLinEMulE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.CrysConn
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
theorem solution (Q : PDPoly B) (x : Q.P) : Q.der x = Q.derLin x := by 
  rfl

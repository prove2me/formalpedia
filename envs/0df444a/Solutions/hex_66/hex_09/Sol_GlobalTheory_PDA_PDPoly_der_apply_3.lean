-- Prove2me | solution 3 for GlobalTheory.PDA.PDPoly.der_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:29:58.06097+00:00
-- url     : https://prove2.me/submissions/dbb8c1e8-56fd-4961-9faa-b975c725a5e1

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Q.der; try unfold Q.derLin; first | rfl | simp_all | ring | omega | grind | aesop)

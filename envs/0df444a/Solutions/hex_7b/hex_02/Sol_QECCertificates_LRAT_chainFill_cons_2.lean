-- Prove2me | solution 2 for QECCertificates.LRAT.chainFill_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:33:35.745127+00:00
-- url     : https://prove2.me/submissions/7d83cbf1-c1d6-47e9-9d73-b6a8f304bde1

module
public import Definitions.hex_1f.hex_1b.Def_LeanPool_QECCertificates_Reflect_Encode
public import Definitions.hex_ac.hex_91.Def_LeanPool_QECCertificates_Reflect_Complete
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates QECCertificates.LRAT
theorem solution (σ : Assign) (x : Nat) (rest : List Nat) (acc : Bool) (c t : Nat) :
    chainFill σ (x :: rest) acc c t =
      (if t = c then (acc ^^ σ x) else chainFill σ rest (acc ^^ σ x) (c + 1) t) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

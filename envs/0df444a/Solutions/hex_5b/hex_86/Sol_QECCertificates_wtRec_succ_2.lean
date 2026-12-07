-- Prove2me | solution 2 for QECCertificates.wtRec_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:06:13.978479+00:00
-- url     : https://prove2.me/submissions/cd1e454d-52a4-4a3d-82b1-9d95943801c0

module
public import Definitions.hex_15.hex_05.Def_LeanPool_QECCertificates_GF2_Basic
public import Definitions.hex_aa.hex_6e.Def_LeanPool_QECCertificates_GF2_WeightEnum
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (v : Vec (n + 1)) :
    wtRec (n + 1) v
      = wtRec n (fun i => v i.castSucc) + (if v (Fin.last n) = 0 then 0 else 1) := by 
  rfl

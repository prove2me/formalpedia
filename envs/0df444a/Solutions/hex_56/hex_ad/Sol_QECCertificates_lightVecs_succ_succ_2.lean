-- Prove2me | solution 2 for QECCertificates.lightVecs_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:07:18.748701+00:00
-- url     : https://prove2.me/submissions/3df93508-f5e2-450b-b3f5-8eb458539bae

module
public import Definitions.hex_15.hex_05.Def_LeanPool_QECCertificates_GF2_Basic
public import Definitions.hex_aa.hex_6e.Def_LeanPool_QECCertificates_GF2_WeightEnum
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (n w : ℕ) :
    lightVecs (n + 1) (w + 1) = (lightVecs n (w + 1)).map (fun u => snocV u 0)
      ++ (lightVecs n w).map (fun u => snocV u 1) := by 
  rfl

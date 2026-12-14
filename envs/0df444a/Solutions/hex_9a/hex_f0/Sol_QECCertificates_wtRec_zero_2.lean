-- Prove2me | solution 2 for QECCertificates.wtRec_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:27:55.268008+00:00
-- url     : https://prove2.me/submissions/3da80425-65cf-431a-9d0f-b46baa486216

module
public import Definitions.hex_15.hex_05.Def_LeanPool_QECCertificates_GF2_Basic
public import Definitions.hex_aa.hex_6e.Def_LeanPool_QECCertificates_GF2_WeightEnum
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (v : Vec 0) : wtRec 0 v = 0 := by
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
  | (try unfold wtRec; first | rfl | simp_all | ring | omega | grind | aesop)

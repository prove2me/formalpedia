-- Prove2me | solution 2 for QECCertificates.vee_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:59:12.151702+00:00
-- url     : https://prove2.me/submissions/49452072-edd9-4024-a58f-dad21f4953de

module
public import Definitions.hex_15.hex_05.Def_LeanPool_QECCertificates_GF2_Basic
public import Definitions.hex_ea.hex_a8.Def_LeanPool_QECCertificates_GF2_KunnethCore
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open _root_.Matrix
open scoped BigOperators
variable {p q r s a b : ℕ}
theorem solution (u : Fin a → Vec p) (C : VMat a s) (i : Fin p) (j : Fin s) :
    vee u C (i, j) = ∑ k, C (k, j) * u k i := by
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
  | (try unfold vee; first | rfl | simp_all | ring | omega | grind | aesop)

-- Prove2me | solution 3 for QECCertificates.sum_ite_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:02:20.411616+00:00
-- url     : https://prove2.me/submissions/07ae9722-e7fe-4aaf-8da8-e4003e164514

module
public import Definitions.hex_16.hex_ed.Def_LeanPool_QECCertificates_GF2_RowReduce
public import Definitions.hex_d7.hex_d1.Def_LeanPool_QECCertificates_GF2_KernelBasis
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (u : Vec n) (a : Fin n) :
    ∑ i, (if i = a then u i else 0) = u a := by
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

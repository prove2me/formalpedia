-- Prove2me | solution 2 for QECCertificates.sum_ite_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:10.235782+00:00
-- url     : https://prove2.me/submissions/c1a2498f-6e9c-458f-aaaf-aad6f0e2a0d2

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
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp

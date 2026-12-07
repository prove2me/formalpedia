-- Prove2me | solution 2 for QECCertificates.lp_row_count_Z
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:05:25.285963+00:00
-- url     : https://prove2.me/submissions/fd5d041f-6c94-41df-b3cb-719073709b8a

module
public import Definitions.hex_63.hex_09.Def_LeanPool_QECCertificates_GF2_HGP
public import Definitions.hex_ca.hex_13.Def_LeanPool_QECCertificates_GF2_LiftedProduct
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {G : Type*} [Group G]
omit [Group G]
theorem solution [Fintype G] {nA nB : ℕ} :
    Fintype.card ((Fin nA × Fin nB) × G) = nA * nB * Fintype.card G := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

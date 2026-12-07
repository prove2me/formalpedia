-- Prove2me | solution 2 for QECCertificates.mem_spanL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:45.09537+00:00
-- url     : https://prove2.me/submissions/7126a22f-29cf-4aa2-9c99-1f82135f4e62

module
public import Definitions.hex_34.hex_8b.Def_LeanPool_QECCertificates_RowspaceKernel
public import Definitions.hex_15.hex_05.Def_LeanPool_QECCertificates_GF2_Basic
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution {L : List (Vec n)} {x : Vec n} :
    x ∈ spanL L ↔ x ∈ Submodule.span (ZMod 2) {y | y ∈ L} := by 
  exact Iff.rfl

-- Prove2me | solution 2 for QECCertificates.lpExpandR_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:08:27.088724+00:00
-- url     : https://prove2.me/submissions/2b9718a8-dfe4-4e91-956e-d67d57f9e845

module
public import Definitions.hex_63.hex_09.Def_LeanPool_QECCertificates_GF2_HGP
public import Definitions.hex_ca.hex_13.Def_LeanPool_QECCertificates_GF2_LiftedProduct
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {G : Type*} [Group G]
theorem solution {mA nA : ℕ} (A : Matrix (Fin mA) (Fin nA) (G → ZMod 2))
    (i : Fin mA) (σ : G) (j : Fin nA) (τ : G) :
    lpExpandR A (i, σ) (j, τ) = leftMulMat (A i j) σ τ := by 
  rfl

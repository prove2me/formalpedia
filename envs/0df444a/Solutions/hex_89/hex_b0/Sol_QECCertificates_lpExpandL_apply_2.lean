-- Prove2me | solution 2 for QECCertificates.lpExpandL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:08:33.621115+00:00
-- url     : https://prove2.me/submissions/2e044c10-b5fb-4754-8327-ecbbc88cdda3

module
public import Definitions.hex_63.hex_09.Def_LeanPool_QECCertificates_GF2_HGP
public import Definitions.hex_ca.hex_13.Def_LeanPool_QECCertificates_GF2_LiftedProduct
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {G : Type*} [Group G]
theorem solution {mB nB : ℕ} (B : Matrix (Fin mB) (Fin nB) (G → ZMod 2))
    (s : Fin mB) (σ : G) (t : Fin nB) (τ : G) :
    lpExpandL B (s, σ) (t, τ) = rightMulMat (B s t) σ τ := by 
  rfl

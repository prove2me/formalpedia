-- Prove2me | solution 1 for UnitaryProducts.PaperProof.transfer_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:35:26.944252+00:00
-- url     : https://prove2.me/submissions/331ec5c6-9224-40fb-9234-5d903e30a1b2

module
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (P Q Pt Qt U W A B : 𝕄) :
    (1 - Qt) * A * W * B * Pt - (1 - Q) * U * P =
      (1 - Qt) * (A * W * B - U) * Pt +
        (Q - Qt) * U * P + (1 - Qt) * U * (Pt - P) := by
  noncomm_ring
end UnitaryProducts.PaperProof

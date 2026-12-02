-- Prove2me | solution 1 for UnitaryProducts.PaperProof.transfer_phase_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:35:28.84121+00:00
-- url     : https://prove2.me/submissions/0434d812-180a-4210-afd5-ddc4864a69d4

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
theorem _root_.solution {Pt Qt A B : 𝕄} (W : 𝕄)
    (hA : A ∈ unitary 𝕄) (hB : B ∈ unitary 𝕄)
    (hAQ : Commute A Qt) (hBP : Commute B Pt) :
    ‖(1 - Qt) * A * W * B * Pt‖ = ‖(1 - Qt) * W * Pt‖ := by
  have hleft : (1 - Qt) * A = A * (1 - Qt) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hAQ.eq]
  have hmove : (1 - Qt) * A * W * B * Pt =
      A * ((1 - Qt) * W * Pt) * B := by
    rw [hleft]
    simp only [mul_assoc, hBP.eq]
  rw [hmove, CStarRing.norm_mul_mem_unitary _ hB,
    CStarRing.norm_mem_unitary_mul _ hA]
end UnitaryProducts.PaperProof

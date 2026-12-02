-- Prove2me | solution 1 for UnitaryProducts.eq_of_evol_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:15:41.58446+00:00
-- url     : https://prove2.me/submissions/eb913799-873c-4afe-807e-e3e7ff92a2aa

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Theorems.hex_e8.hex_bb.Thm_UnitaryProducts_cfc_argBranch_evol

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real UnitaryProducts.Corrector
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution [NeZero d] {A B : 𝕄} {α r : ℝ} (hr : r < π)
    (hA : A.IsHermitian) (hAn : ‖A - ((-α : ℝ) : ℂ) • 1‖ ≤ r)
    (hB : B.IsHermitian) (hBn : ‖B - ((-α : ℝ) : ℂ) • 1‖ ≤ r)
    (h : evol A 1 = evol B 1) : A = B := by
  rw [← cfc_argBranch_evol hr hA hAn, ← cfc_argBranch_evol hr hB hBn, h]
end UnitaryProducts

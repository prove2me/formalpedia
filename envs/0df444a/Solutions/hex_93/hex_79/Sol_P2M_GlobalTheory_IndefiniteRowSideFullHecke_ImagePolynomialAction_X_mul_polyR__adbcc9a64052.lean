-- Prove2me | solution 1 for P2M_GlobalTheory_IndefiniteRowSideFullHecke_ImagePolynomialAction_X_mul_polyR__adbcc9a64052
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:11:24.589036+00:00
-- url     : https://prove2.me/submissions/8563e0ce-139f-48f0-bcdd-baa46038f62f

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction
open PowerSeries GlobalTheory.BK
namespace GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction
theorem _root_.solution (l e : ℕ) (U : Finset ℤ) (η : ℕ) :
    Polynomial.X * polyR₁ l e U η = polyR l e U η - Polynomial.C ((polyR l e U η).eval 0) := by
  rw [polyR₁, mul_comm, ← Polynomial.coeff_zero_eq_eval_zero]
  exact eq_sub_of_add_eq (Polynomial.divX_mul_X_add _)
end GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction

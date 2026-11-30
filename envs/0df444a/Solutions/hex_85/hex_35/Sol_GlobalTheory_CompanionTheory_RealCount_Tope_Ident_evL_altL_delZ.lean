-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.Tope.Ident.evL_altL_delZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:19:43.581421+00:00
-- url     : https://prove2.me/submissions/9eb1ca8d-9bfa-4036-8eca-2e688257c071

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_35.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialCoefficientComparison
import Definitions.hex_88.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightPolynomialTraceIdentity
import Theorems.hex_97.hex_de.Thm_GlobalTheory_CompanionTheory_RealCount_Tope_Ident_evL_altL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope GlobalTheory.CompanionTheory.RealCount.Tope.Ident
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCount.Tope.Ident
theorem _root_.solution (z : Fin n → ℂˣ) :
    evL z (altL (delZ n)) = (Matrix.of fun i j : Fin n => (z i : ℂ) ^ (n - 1 - (j : ℕ))).det := by
  rw [evL_altL]
  congr 1
end GlobalTheory.CompanionTheory.RealCount.Tope.Ident

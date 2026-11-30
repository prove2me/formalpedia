-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.prod_prs_eq_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:47:16.214157+00:00
-- url     : https://prove2.me/submissions/bb1717d7-3b11-41f6-a45d-78ceb6a1c49d

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_f4.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VandermondeSquares

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId
namespace GlobalTheory.CompanionTheory.CoefId
theorem _root_.solution {n : ℕ} (f : Fin n × Fin n → ℂ) :
    ∏ p ∈ prs n, f p = ∏ i : Fin n, ∏ j ∈ Ioi i, f (i, j) := by
  apply Finset.prod_finset_product
  intro p
  simp [prs]
end GlobalTheory.CompanionTheory.CoefId

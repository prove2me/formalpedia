-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealMult.Short.d_self_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:08:53.515141+00:00
-- url     : https://prove2.me/submissions/5fdce218-4c8c-4bca-8a0e-c91ba8db9410

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_5a.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignAntisymmetric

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.Short
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (dot nsq)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealMult.Short
theorem _root_.solution (u : Fin n → ℝ) : 0 ≤ dot u u :=
  sum_nonneg fun a _ => mul_self_nonneg _
end GlobalTheory.CompanionTheory.RealMult.Short

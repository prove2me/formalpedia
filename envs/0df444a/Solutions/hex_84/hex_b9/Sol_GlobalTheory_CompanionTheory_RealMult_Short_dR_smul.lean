-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealMult.Short.dR_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:35:42.55298+00:00
-- url     : https://prove2.me/submissions/87096576-e744-436c-b2e1-47a840fe91e8

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_5a.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignAntisymmetric
import Theorems.hex_87.hex_c7.Thm_GlobalTheory_CompanionTheory_RealMult_Short_dL_smul
import Theorems.hex_ca.hex_9c.Thm_GlobalTheory_CompanionTheory_RealMult_Short_d_comm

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
theorem _root_.solution (c : ℝ) (u w : Fin n → ℝ) : dot u (c • w) = c * dot u w := by
  rw [d_comm, dL_smul, d_comm]
end GlobalTheory.CompanionTheory.RealMult.Short

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajC.hm_swp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:38:18.650311+00:00
-- url     : https://prove2.me/submissions/bc054912-d99e-4374-b2e8-4c55c2590e21

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Theorems.hex_16.hex_4c.Thm_GlobalTheory_CompanionTheory_MajC_dt_swp
import Theorems.hex_c9.hex_1f.Thm_GlobalTheory_CompanionTheory_MajC_col_swp
import Theorems.hex_7c.hex_ee.Thm_GlobalTheory_CompanionTheory_MajC_norm_swp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC
namespace GlobalTheory.CompanionTheory.MajC
theorem _root_.solution (ε β : ℝ) (N : ℕ) (h : M22) : hm ε N β (swp h) = hm ε N β h := by
  unfold hm
  rw [dt_swp, col_swp, norm_swp]
end GlobalTheory.CompanionTheory.MajC

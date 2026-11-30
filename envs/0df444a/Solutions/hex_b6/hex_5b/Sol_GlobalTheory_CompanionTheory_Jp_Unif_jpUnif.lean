-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Unif.jpUnif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:27:01.591843+00:00
-- url     : https://prove2.me/submissions/30b23057-fee3-49b5-9ed1-12d20d0a4cf7

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_22.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundednessStatement
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_CompanionTheory_Jp_Unif_integral_level
import Theorems.hex_d3.hex_a8.Thm_GlobalTheory_CompanionTheory_Jp_Unif_finite_quotient_level_square_congruence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Unif
namespace GlobalTheory.CompanionTheory.Jp.Unif
theorem _root_.solution : JpUnif := by
  intro O _ _ _ _ n ϖ hϖ X _ _ _ ν _ _ ρ hρ hN φ hφ
  haveI := finite_quotient_level_square_congruence n hϖ
  exact integral_level ν (Gam2 (n := n) ϖ) ρ hρ hN φ hφ
end GlobalTheory.CompanionTheory.Jp.Unif

-- Prove2me | solution 3 for PositivityTheory.Rg.Sw.Glob.DCalcCH.mR_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:38:23.868695+00:00
-- url     : https://prove2.me/submissions/470dbba9-9fbd-4e7e-aafa-1a9e5489569e

import Definitions.hex_c6.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcB
import Definitions.hex_ca.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DCalcCH
open DCalcH DCalcBH
variable {m n : ℕ}
theorem solution : mR (1 : GR n) = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop

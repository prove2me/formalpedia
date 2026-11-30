-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HarmCone.dsg_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:27:40.452134+00:00
-- url     : https://prove2.me/submissions/ca20686b-3275-4373-8a84-cb58c62ac05e

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_04.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealFirstNilpotent
import Theorems.hex_3c.hex_75.Thm_GlobalTheory_CompanionTheory_HarmCone_mul_sg_self
import Theorems.hex_85.hex_d8.Thm_GlobalTheory_CompanionTheory_HarmCone_neg_abs_le_mul_sg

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
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HarmCone
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.HarmCone
theorem _root_.solution (lev lev' : Fin n → ℕ) (x b : Fin n) :
    0 ≤ ((lev x : ℝ) - lev b) * dsg lev lev' x b := by
  unfold dsg
  rw [mul_sub, mul_sg_self]
  have := neg_abs_le_mul_sg lev' ((lev x : ℝ) - lev b) x b
  linarith
end GlobalTheory.CompanionTheory.HarmCone

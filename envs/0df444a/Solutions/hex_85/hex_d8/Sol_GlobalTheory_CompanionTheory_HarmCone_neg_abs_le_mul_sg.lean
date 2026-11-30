-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HarmCone.neg_abs_le_mul_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:19:37.347582+00:00
-- url     : https://prove2.me/submissions/0fff0e5b-4c0f-45f4-8f7a-5c374103440e

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_04.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealFirstNilpotent
import Theorems.hex_72.hex_3a.Thm_GlobalTheory_CompanionTheory_HarmCone_sg_cases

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
theorem _root_.solution (lev : Fin n → ℕ) (x : ℝ) (a b : Fin n) : -|x| ≤ x * sg lev a b := by
  have h1 := neg_abs_le x
  have h2 := le_abs_self x
  have h3 := abs_nonneg x
  rcases sg_cases lev a b with h | h | h <;> rw [h] <;> linarith
end GlobalTheory.CompanionTheory.HarmCone

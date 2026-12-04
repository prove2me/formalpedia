-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AnBoot.sr_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:18:36.952455+00:00
-- url     : https://prove2.me/submissions/2f69c3a7-8830-4e8a-a971-3de5388c29a7

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_d2.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UpdateLeUpdate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory.Rg.Rs.An
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AnBoot
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.AnBoot
theorem _root_.solution (x : Fin n → ℝ) {r : ℕ} (h : ¬ (0 < r ∧ r < n)) : sr x r = 0 := by
  unfold sr
  rw [dif_neg h]
end GlobalTheory.CompanionTheory.AnBoot

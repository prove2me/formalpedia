-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.bOne_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:31:41.462033+00:00
-- url     : https://prove2.me/submissions/118689bf-a54b-45b1-a3f0-c701df2a2e2f

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Theorems.hex_ec.hex_6d.Thm_Formalism_MainNotions_BridgeLemma_bOne_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (j : ℕ) (h1 : 1 ≤ j) (h2 : j < D.R.m) :
    bOne D τ j + 1 ≤ bOne D τ (j + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : i < D.R.m := by omega
  have hi' : i + 1 < D.R.m := h2
  rw [bOne_succ D τ i hi, bOne_succ D τ (i + 1) hi']
  have g1 := (D.hc τ).gap_be ⟨i, hi⟩
  have g2 := (D.hc τ).gap_eb ⟨i, hi⟩ hi'
  have ht : (0 : ℚ) ≤ D.R.t := Nat.cast_nonneg _
  have h3 : ((D.hc τ).b ⟨i, hi⟩ : ℚ) + 1 ≤ (D.hc τ).b ⟨i + 1, hi'⟩ := by linarith
  exact_mod_cast h3
end Formalism.MainNotions.BridgeLemma

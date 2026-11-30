-- Prove2me | solution 1 for Formalism.MainNotions.S.node_gaps_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:46:46.997664+00:00
-- url     : https://prove2.me/submissions/a54ee733-b1c3-4f55-a64c-36025aba5d81

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_51.hex_47.Thm_Formalism_MainNotions_S_one_lt_scL
import Theorems.hex_82.hex_14.Thm_Formalism_MainNotions_S_bOne_succ
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable (P : ParameterChoice' D L)
include P
namespace Formalism.MainNotions.S
theorem _root_.solution (SzNo : SizeNodes L) (Cl : ℝ) (hCl : Cl ≤ XX L) (τ : D.what₂.Tau) (j : ℕ) (h1 : 1 ≤ j)
    (h2 : j + 1 ≤ D.R.m) :
    Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * L.sc.L ≤ bOne D τ (j + 1) - bOne D τ j := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have a := (P.nodes_gap τ j (by omega)).1
  have b := SzNo.2.2.1
  have hL : 0 ≤ L.sc.L := (lt_trans one_pos (one_lt_scL L)).le
  have c : Cl * ((D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * L.sc.L) ≤ XX L * ((D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * L.sc.L) :=
    mul_le_mul_of_nonneg_right hCl (by positivity)
  rw [bOne_succ τ (j + 1) (by omega), bOne_succ τ j (by omega)]
  push_cast at a
  unfold LevelStarExponents.h0 at a
  unfold XX at c
  linarith
end Formalism.MainNotions.S

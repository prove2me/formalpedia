-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.Kflat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:21:24.563243+00:00
-- url     : https://prove2.me/submissions/ad3cbda9-2b7c-40b4-8fa9-9e2e5a5d1f0d

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_27.hex_9a.Thm_Formalism_MainNotions_G_CountingStatementReduction_Kflat_num

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {CYb Cde Ck CD Cb Cc : ℝ} (hCYb : 1 ≤ CYb) (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X)
    (hs : (X.s : ℝ) ≤ X.L.Y) :
    ((((⌊(X.L.a : ℝ) + X.L.a / (X.L.k * X.L.Y) + X.xa⌋₊ : ℕ) : ℝ) / X.L.a) ^ X.r) ^ X.s ≤ Real.exp 3 := by
  obtain ⟨h0, -, hxa0, hxa, -⟩ := hH
  obtain ⟨hY, hpk, ⟨s0, hs0, -⟩, -, -, -, -, hLa8, hb', -, -, -, -, hYb, hLak, -, -, hpa, -⟩ := h0
  have hN : (1 : ℝ) ≤ X.L.N := by
    unfold Formalism.MainNotions.ColumnSystems.Loc.N
    exact_mod_cast Finset.card_pos.2 ⟨s0, hs0⟩
  have hLa0 : 0 ≤ X.L.La C0 := by
    have h1 : (1 : ℝ) ≤ X.L.N * X.L.Y := by nlinarith
    have := Real.log_nonneg h1
    linarith
  have hp0 : (0 : ℝ) ≤ (X.L.p : ℝ) := Nat.cast_nonneg _
  have hA : (0 : ℝ) < (X.L.a : ℝ) := by
    by_contra h
    have hz : (X.L.a : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [hz, zero_div] at hpa
    linarith
  exact Kflat_num (X.L.a : ℝ) X.L.k X.L.Y (X.L.La C0) X.L.b' X.xa (X.L.p : ℝ) X.L.Yb X.L.N X.r X.s rfl hY hpk hN hLa0
    hb' (hCYb.trans hYb) hLak hA hpa hxa0 hxa hs
end Formalism.MainNotions.G.CountingStatementReduction

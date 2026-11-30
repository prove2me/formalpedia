-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.badShare_le_of_goodShare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:21:28.936575+00:00
-- url     : https://prove2.me/submissions/e1f74e6c-0c2c-4fb5-bc37-2c888d38dc2c

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_19.hex_f4.Thm_Formalism_MainNotions_G_CountingStatementReduction_finrank_le_of_le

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
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} {V : Type*}
  [AddCommGroup V] [Module O V] {be : V → V → KK O} {L L₁ : Submodule O V} {D D' κ : ℝ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (hκ : 0 ≤ κ) (h : GoodShare p be L D κ) : badShare p be L D ≤ κ := by
  unfold badShare
  split_ifs with h0
  · exact hκ
  · obtain ⟨L₁, hg, hr⟩ := h
    have hpos : (0 : ℝ) < (Module.finrank O L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hb : BddAbove {n : ℕ | ∃ L₁ : Submodule O V, GoodSub p be L L₁ D ∧ Module.finrank O L₁ = n} :=
      ⟨Module.finrank O L, by rintro n ⟨L', hL', rfl⟩; exact finrank_le_of_le hL'.1.1 h0⟩
    have h1 : Module.finrank O L₁ ≤
        sSup {n : ℕ | ∃ L₁ : Submodule O V, GoodSub p be L L₁ D ∧ Module.finrank O L₁ = n} :=
      le_csSup hb ⟨L₁, hg, rfl⟩
    have h2 : (Module.finrank O L₁ : ℝ) ≤
        ((sSup {n : ℕ | ∃ L₁ : Submodule O V, GoodSub p be L L₁ D ∧ Module.finrank O L₁ = n} : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [div_le_iff₀ hpos]
    linarith
end Formalism.MainNotions.G.CountingStatementReduction

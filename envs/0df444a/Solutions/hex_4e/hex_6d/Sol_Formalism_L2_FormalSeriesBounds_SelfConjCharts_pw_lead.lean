-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjCharts.pw_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:35:16.740305+00:00
-- url     : https://prove2.me/submissions/eb2b1789-9656-475c-92de-17e8d6160169

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_31.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentityPlainChartOfThree
import Definitions.hex_e9.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_TripleSubstSecondCoordinate
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_39.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AlongCvSmul
import Theorems.hex_a4.hex_8b.Thm_Formalism_L2_FormalSeriesBounds_coeff_subst_X_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
open MaximalIdealCongruence MvPowerSeries
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
namespace Formalism.L2.FormalSeriesBounds.SelfConjCharts
theorem _root_.solution (γ : κ → PowerSeries C) {n : ℕ} (hn : 0 < n) (i : κ) :
    PowerSeries.coeff n (pw n γ i) = PowerSeries.coeff 1 (γ i) := by
  unfold pw
  have := coeff_subst_X_pow hn (γ i) 1
  rwa [mul_one] at this
end Formalism.L2.FormalSeriesBounds.SelfConjCharts

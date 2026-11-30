-- Prove2me | solution 1 for P2M_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_ex_lg_at__495c9da45091
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:55:21.284242+00:00
-- url     : https://prove2.me/submissions/ec3c4976-e4f5-4c58-b658-8758a1a37ac4

import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_3f.hex_0d.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingCore
import Theorems.hex_70.hex_11.Thm_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_lg0
import Theorems.hex_1f.hex_5b.Thm_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_exlg
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LogarithmSeriesLinearTerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.LogarithmSeriesLinearTerm
theorem _root_.solution (Y : FBChart C V O dd) {τ : Type} (A : Fin dd → MvPowerSeries τ C)
    (hA : ∀ j, MvPowerSeries.constantCoeff (A j) = 0) (i : Fin dd) :
    MvPowerSeries.subst (fun j => MvPowerSeries.subst A (un1 (Y.lg j))) (un1 (Y.ex i)) = A i := by
  have hA' := MvPowerSeries.hasSubst_of_constantCoeff_zero hA
  have hL : MvPowerSeries.HasSubst (fun j => un1 (Y.lg j)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (lg0 Y)
  rw [← MvPowerSeries.subst_comp_subst_apply hL hA', exlg Y, MvPowerSeries.subst_X hA']
end Formalism.L2.FormalSeriesBounds.LogarithmSeriesLinearTerm

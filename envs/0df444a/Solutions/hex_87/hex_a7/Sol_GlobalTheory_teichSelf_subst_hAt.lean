-- Prove2me | solution 1 for GlobalTheory.teichSelf_subst_hAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:57:25.986119+00:00
-- url     : https://prove2.me/submissions/9d7f2c70-d97b-4f3b-8d2b-872685f174fe

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralEndOfLadicActionLimitStatement
import Definitions.hex_4e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusLiftEmbeddingsUnitStatement
import Definitions.hex_ca.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointTeichmullerEndSelfConjugatePlace
import Theorems.hex_2c.hex_22.Thm_GlobalTheory_teichSelf_cc_pair
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6a.hex_5b.Thm_GlobalTheory_ActLimit_TendsS_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory
open MvPowerSeries
variable {C : Type} [Field C]
variable {d d' dd : ℕ} {I I' : Fin 2 → Type}
namespace GlobalTheory
theorem _root_.solution {κ τ υ : Type} [Fintype κ] [Finite τ] (X : RawChart C d I κ)
    (a a' : κ → MvPowerSeries τ C) (ha : ∀ i, constantCoeff (a i) = 0) (ha' : ∀ i, constantCoeff (a' i) = 0)
    (b : τ → MvPowerSeries υ C) (hb : ∀ i, constantCoeff (b i) = 0) :
    subst b (hAt X a a') = hAt X (fun y => subst b (a y)) (fun y => subst b (a' y)) := by
  have hB := hasSubst_of_constantCoeff_zero hb
  unfold hAt
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (teichSelf_cc_pair a a' ha ha')) hB]
  congr 1
  funext z
  split_ifs <;> rfl
end GlobalTheory
